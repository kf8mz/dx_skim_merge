#!/usr/bin/env python3
r"""
dx_merge_gui.py - GUI DXSpider + CW Skimmer merge proxy with PSK Reporter upload.

    DXSpider  --\
                 >-- [this program] -- telnet server --> N1MM
    CW Skimmer --/                  \-- UDP/IPFIX ----> PSK Reporter (skimmer decodes only)

Four independent services, each with its own Start/Stop (or all at once):
    DXSpider link | CW Skimmer link | Merged server | PSK Reporter upload

Local commands a telnet client (N1MM) can type to the merged server:
    sh/skimmer [n]     last n skimmer spots (default 20, max 200), newest first
Everything else is forwarded to DXSpider.

Python 3.8+, standard library only (tkinter ships with the python.org Windows installer).
Settings are saved to dx_merge_settings.json next to this script
(the Spider password, if you enter one, is stored there in plain text).
"""
import asyncio
import json
import os
import queue
import random
import re
import socket
import struct
import threading
import time
import tkinter as tk
from collections import deque
from datetime import datetime, timezone
from tkinter import messagebox, ttk

SETTINGS_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "dx_merge_settings.json")
SOFTWARE = "KF8I-MRG 1.1 (DXSpider/CWSkimmer merge)"

DEFAULTS = {
    "spider_host": "", "spider_port": 7300, "spider_call": "KF8I-5",
    "spider_password": "", "spider_cmds": "",
    "skimmer_host": "", "skimmer_port": 7300, "skimmer_call": "KF8I",
    "listen_host": "0.0.0.0", "listen_port": 7373, "node_name": "KF8I-MRG",
    "dedupe_window": 300.0, "dedupe_khz": 0.5,
    "min_snr_on": False, "min_snr": 6, "tag": False,
    "psk_enabled": False, "psk_call": "KF8I", "psk_locator": "EN70va", "psk_antenna": "",
    "psk_test": False, "psk_interval": 300, "psk_repeat_min": 30,
    "autostart": False,
}
FILTER_KEYS = ("dedupe_window", "dedupe_khz", "min_snr_on", "min_snr", "tag")
SERVICES = ("server", "spider", "skimmer", "psk")
TITLES = {"server": "Merged server", "spider": "DXSpider", "skimmer": "CW Skimmer",
          "psk": "PSK Reporter"}

IAC_RE = re.compile(rb"\xff[\xfb-\xfe].|\xff[\xf0-\xfa]|\xff\xff")
PROMPT_RE = re.compile(r"(login|call|callsign|name)\s*[:>?]?\s*$", re.IGNORECASE)
PASS_RE = re.compile(r"pass(word|wd)?\s*[:>?]?\s*$", re.IGNORECASE)
SPOT_RE = re.compile(
    r"^DX de\s+(?P<spotter>[^\s:]+):?\s+(?P<freq>\d+(?:\.\d+)?)\s+(?P<dx>\S+)"
    r"\s*(?P<comment>.*?)\s*(?P<time>\d{4}Z)?\s*$",
    re.IGNORECASE,
)
SNR_RE = re.compile(r"(-?\d+)\s*dB", re.IGNORECASE)
SK_CMD_RE = re.compile(r"^(?:sh|show)/(?:sk|skim|skimmer|skimmers)(?:\s+(\d+))?\s*$", re.IGNORECASE)
LOC_RE = re.compile(r"^[A-R]{2}[0-9]{2}([A-X]{2}([0-9]{2})?)?$", re.IGNORECASE)


def clean(data: bytes) -> str:
    return IAC_RE.sub(b"", data).decode("latin-1")


def load_settings():
    cfg = dict(DEFAULTS)
    try:
        with open(SETTINGS_FILE, encoding="utf-8") as fh:
            saved = json.load(fh)
        for k, default in DEFAULTS.items():
            if k in saved and type(saved[k]) is type(default):
                cfg[k] = saved[k]
    except (OSError, ValueError):
        pass
    return cfg


def save_settings(cfg):
    try:
        with open(SETTINGS_FILE, "w", encoding="utf-8") as fh:
            json.dump(cfg, fh, indent=2)
    except OSError:
        pass


def filters_from(cfg):
    return {
        "dedupe_window": float(cfg["dedupe_window"]),
        "dedupe_khz": float(cfg["dedupe_khz"]),
        "min_snr": int(cfg["min_snr"]) if cfg["min_snr_on"] else None,
        "tag": bool(cfg["tag"]),
    }


# ======================================================================
#  PSK Reporter (IPFIX over UDP) - format per https://pskreporter.info/pskdev.html
# ======================================================================
PSK_HOST = "report.pskreporter.info"
PSK_PORT, PSK_TEST_PORT = 4739, 14739
ENTERPRISE = 30351
TID_RX, TID_TX = 0x9A92, 0x9A93          # arbitrary link ids (256..65535)
PSK_MAX_PAYLOAD = 1300                   # keep datagrams well under the 1400 byte guideline
BANDS = [(1800, 2000, "160m"), (3500, 4000, "80m"), (5300, 5420, "60m"), (7000, 7300, "40m"),
         (10100, 10150, "30m"), (14000, 14350, "20m"), (18068, 18168, "17m"),
         (21000, 21450, "15m"), (24890, 24990, "12m"), (28000, 29700, "10m"), (50000, 54000, "6m")]


def band_of(khz):
    for lo, hi, name in BANDS:
        if lo <= khz <= hi:
            return name
    return f"{int(khz // 1000)}MHz"


def _s(text):                              # length-prefixed UTF-8 string, max 254 bytes
    b = text.encode("utf-8")[:254]
    return bytes([len(b)]) + b


def _ef(field_id, length):                 # enterprise-specific field specifier
    return struct.pack("!HHI", 0x8000 | field_id, length, ENTERPRISE)


class PskPacker:
    """Builds IPFIX datagrams: header + (templates) + receiver record + sender records."""

    def __init__(self, call, locator, antenna, test=False):
        self.domain = random.getrandbits(32)
        self.seq = 0
        self.packets = 0
        self.last_tmpl = 0.0
        self.info_source = 0x81 if test else 1      # 0x80 bit = test transmission
        # receiver options template: callsign, locator, software, antenna
        body = struct.pack("!HHH", TID_RX, 4, 1) + _ef(2, 0xFFFF) + _ef(4, 0xFFFF) \
            + _ef(8, 0xFFFF) + _ef(9, 0xFFFF) + b"\x00\x00"
        self.rx_tmpl = struct.pack("!HH", 3, 4 + len(body)) + body
        # sender template: callsign, frequency(4), sNR(1), mode, informationSource(1), flowStartSeconds(4)
        body = struct.pack("!HH", TID_TX, 6) + _ef(1, 0xFFFF) + _ef(5, 4) + _ef(6, 1) \
            + _ef(10, 0xFFFF) + _ef(11, 1) + struct.pack("!HH", 150, 4)
        self.tx_tmpl = struct.pack("!HH", 2, 4 + len(body)) + body
        raw = _s(call) + _s(locator) + _s(SOFTWARE) + _s(antenna)
        total = 4 + len(raw)
        pad = (-total) % 4
        self.rx_rec = struct.pack("!HH", TID_RX, total + pad) + raw + b"\x00" * pad

    def record(self, spot):
        call, freq_hz, snr, t = spot
        return (_s(call) + struct.pack("!I", max(0, min(freq_hz, 0xFFFFFFFF)))
                + struct.pack("!b", max(-128, min(127, snr))) + _s("CW")
                + struct.pack("!B", self.info_source) + struct.pack("!I", t))

    def _datagram(self, records, now):
        tmpl = b""
        if self.packets < 3 or now - self.last_tmpl >= 3600:   # templates: first 3 packets, then hourly
            tmpl = self.rx_tmpl + self.tx_tmpl
            self.last_tmpl = now
        raw = b"".join(records)
        total = 4 + len(raw)
        pad = (-total) % 4
        block = struct.pack("!HH", TID_TX, total + pad) + raw + b"\x00" * pad
        body = tmpl + self.rx_rec + block
        head = struct.pack("!HHIII", 10, 16 + len(body), int(now), self.seq, self.domain)
        self.seq += len(records)
        self.packets += 1
        return head + body

    def packets_for(self, spots, now):
        out, cur = [], []
        base = 16 + len(self.rx_tmpl) + len(self.tx_tmpl) + len(self.rx_rec) + 8
        size = base
        for sp in spots:
            rec = self.record(sp)
            if cur and size + len(rec) > PSK_MAX_PAYLOAD:
                out.append(self._datagram(cur, now))
                cur, size = [], base
            cur.append(rec)
            size += len(rec)
        if cur:
            out.append(self._datagram(cur, now))
        return out


# ======================================================================
#  Engine: one asyncio loop in a background thread, hosting four services
# ======================================================================
class Hub:
    def __init__(self, emit):
        self.emit = emit                  # emit(tuple) -> thread-safe queue
        self.cfg = dict(DEFAULTS)
        self.f = filters_from(self.cfg)   # live-updatable filters
        self.tasks = {}                   # service name -> asyncio.Task
        self.clients = {}                 # StreamWriter -> info dict
        self.server = None
        self.spider = None
        self.psk = None                   # dict while the PSK service runs
        self.last_cmd_client = None
        self.last_cmd_time = 0.0
        self.seen = {}
        self.seen_sk = {}
        self.sk_hist = deque(maxlen=500)  # recent skimmer spots (formatted lines)
        self.stats = {"spider": 0, "skimmer": 0, "dup": 0, "snr": 0, "sent": 0}

    # ---- helpers
    def log(self, level, msg):
        self.emit(("log", level, msg))

    def status(self, which, text, color):
        self.emit(("status", which, text, color))

    def publish_clients(self):
        rows = [(i["peer"], i["call"], time.strftime("%H:%M:%S", time.localtime(i["since"])), i["cmds"])
                for i in self.clients.values()]
        self.emit(("clients", rows))
        if self.server is not None:
            c = self.cfg
            self.status("server", f"Listening on {c['listen_host']}:{c['listen_port']} - "
                                  f"{len(rows)} client(s)", "green")

    # ---- service control
    async def start_service(self, name, cfg):
        old = self.tasks.get(name)
        if old is not None and not old.done():
            return
        self.cfg = cfg
        self.f = filters_from(cfg)
        if name == "server":
            coro = self._server_service(cfg)
        elif name == "spider":
            cmds = [x.strip() for x in cfg["spider_cmds"].splitlines() if x.strip()]
            coro = self._upstream_service("spider", cfg["spider_host"], cfg["spider_port"],
                                          cfg["spider_call"], cfg["spider_password"], cmds)
        elif name == "skimmer":
            coro = self._upstream_service("skimmer", cfg["skimmer_host"], cfg["skimmer_port"],
                                          cfg["skimmer_call"], "", [])
        elif name == "psk":
            coro = self._psk_service(cfg)
        else:
            return
        task = asyncio.get_running_loop().create_task(coro)
        task.add_done_callback(lambda t, n=name: self._svc_done(n, t))
        self.tasks[name] = task
        self.emit(("svc", name, True))

    def _svc_done(self, name, task):
        if self.tasks.get(name) is not task:      # stopped on purpose; stop_service reports it
            return
        self.tasks.pop(name, None)
        if not task.cancelled() and task.exception() is not None:
            self.log("error", f"[{name}] service crashed: {task.exception()!r}")
            self.status(name, f"Crashed: {task.exception()}", "red")
        self.emit(("svc", name, False))

    async def stop_service(self, name):
        task = self.tasks.pop(name, None)
        if task is not None:
            task.cancel()
            await asyncio.gather(task, return_exceptions=True)
            self.status(name, "Stopped", "grey")
        self.emit(("svc", name, False))

    async def stop_all(self):
        for n in SERVICES:
            await self.stop_service(n)

    # ---- spots
    def _dup(self, seen, call, freq):
        now = time.monotonic()
        window, tol = self.f["dedupe_window"], self.f["dedupe_khz"]
        if len(seen) > 5000:
            for c in list(seen):
                seen[c] = [(f, t) for f, t in seen[c] if now - t < window]
                if not seen[c]:
                    del seen[c]
        lst = [(f, t) for f, t in seen.get(call, []) if now - t < window]
        dup = any(abs(f - freq) <= tol for f, _ in lst)
        if not dup:
            lst.append((freq, now))
        seen[call] = lst
        return dup

    def handle_spot(self, source, line):
        m = SPOT_RE.match(line)
        if not m:
            return
        self.stats[source] += 1
        spotter = m["spotter"].upper()
        freq = float(m["freq"])
        dx = m["dx"].upper()
        comment = m["comment"].strip()
        t = (m["time"] or datetime.now(timezone.utc).strftime("%H%MZ")).upper()
        f = self.f
        if source == "skimmer":
            self.psk_offer(dx, freq, comment)                 # PSK gets every skimmer decode
            if f["min_snr"] is not None:
                s = SNR_RE.search(comment)
                if s and int(s.group(1)) < f["min_snr"]:
                    self.stats["snr"] += 1
                    return
        if f["tag"]:
            comment = ("[SK] " if source == "skimmer" else "[CL] ") + comment
        out = f"DX de {spotter + ':':<11}{freq:>9.1f}  {dx:<12} {comment[:28]:<28} {t}"
        if source == "skimmer" and not self._dup(self.seen_sk, dx, freq):
            self.sk_hist.append(out)
        if self._dup(self.seen, dx, freq):
            self.stats["dup"] += 1
            return
        self.broadcast(source, out)

    def broadcast(self, source, text):
        self.emit(("spot", source, text))
        data = (text + "\r\n").encode("latin-1", "replace")
        for w in list(self.clients):
            if w.is_closing() or w.transport.get_write_buffer_size() > 1_000_000:
                self.clients.pop(w, None)
                w.close()
                continue
            w.write(data)
        self.stats["sent"] += 1

    def route_reply(self, line):
        w = self.last_cmd_client
        if w and not w.is_closing() and time.monotonic() - self.last_cmd_time < 15:
            w.write((line + "\r\n").encode("latin-1", "replace"))

    def send_spider(self, cmd):
        if self.spider is None or self.spider.is_closing():
            self.log("warn", "Spider is not connected; command not sent")
            return
        self.last_cmd_client = None
        self.spider.write((cmd + "\r\n").encode("latin-1", "replace"))
        self.emit(("raw", "spider", "tx", "-> " + cmd))

    def last_skimmer(self, n):
        return list(self.sk_hist)[-n:][::-1]

    def show_last_skimmer(self, n):
        lines = self.last_skimmer(n)
        self.emit(("raw", "skimmer", "info", f"--- last {len(lines)} skimmer spot(s), newest first ---"))
        for ln in lines:
            self.emit(("raw", "skimmer", "info", ln))

    # ---- PSK Reporter
    def psk_offer(self, dx, freq_khz, comment):
        p = self.psk
        if p is None:
            return
        s = SNR_RE.search(comment)
        if not s:
            if not p["warned"]:
                p["warned"] = True
                self.log("warn", "PSK: skimmer spot has no 'NN dB' value; such spots are not uploaded")
            return
        if not re.fullmatch(r"[A-Z0-9/]{3,12}", dx) or not any(ch.isdigit() for ch in dx):
            return
        now = time.time()
        key = (dx, band_of(freq_khz))
        last = p["last"].get(key)
        if last is not None and now - last < p["repeat"]:
            p["skipped"] += 1
            return
        if len(p["last"]) > 5000:
            p["last"] = {k: v for k, v in p["last"].items() if now - v < p["repeat"]}
        if len(p["queue"]) >= 2000:
            return
        p["last"][key] = now
        p["queue"].append((dx, int(round(freq_khz * 1000)), int(s.group(1)), int(now)))
        p["queued"] += 1

    def psk_flush_now(self):
        p = self.psk
        if p is not None and p["test"]:
            p["flush_now"] = True

    async def _psk_service(self, c):
        call, loc = c["psk_call"].upper(), c["psk_locator"]
        test = bool(c["psk_test"])
        port = PSK_TEST_PORT if test else PSK_PORT
        interval = max(30 if test else 300, int(c["psk_interval"]))
        packer = PskPacker(call, loc, c["psk_antenna"], test)
        p = {"queue": [], "last": {}, "warned": False, "queued": 0, "sent": 0, "skipped": 0,
             "packets": 0, "repeat": int(c["psk_repeat_min"]) * 60, "test": test, "flush_now": False}
        self.psk = p
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.setblocking(False)
        loop = asyncio.get_running_loop()
        addr, addr_time = None, 0.0
        next_flush = time.monotonic() + interval + random.uniform(0, 30)   # not clock-synchronised
        tick = 0
        self.log("info", f"PSK Reporter upload started as {call} {loc} -> {PSK_HOST}:{port}"
                         f"{' (TEST MODE)' if test else ''}")
        self.status("psk", f"{call} {loc} -> :{port}{' TEST' if test else ''} | queued 0 | uploaded 0", "green")
        try:
            while True:
                await asyncio.sleep(1)
                now = time.monotonic()
                tick += 1
                if p["queue"] and (now >= next_flush or len(p["queue"]) >= 70 or p["flush_now"]):
                    p["flush_now"] = False
                    spots = p["queue"][:]
                    del p["queue"][:]
                    try:
                        if addr is None or now - addr_time > 3600:
                            infos = await loop.getaddrinfo(PSK_HOST, port, family=socket.AF_INET,
                                                           type=socket.SOCK_DGRAM)
                            addr, addr_time = infos[0][4], now
                        pkts = packer.packets_for(spots, time.time())
                        for pkt in pkts:
                            sock.sendto(pkt, addr)
                        p["packets"] += len(pkts)
                        p["sent"] += len(spots)
                        self.log("info", f"PSK Reporter: sent {len(spots)} spot(s) in {len(pkts)} datagram(s)")
                    except OSError as e:
                        p["queue"][:0] = spots
                        addr = None
                        self.log("warn", f"PSK Reporter send failed ({e}); will retry")
                    next_flush = now + interval + random.uniform(0, 30)
                if tick % 5 == 0:
                    self.status("psk", f"{call} {loc} -> :{port}{' TEST' if test else ''} | "
                                       f"queued {len(p['queue'])} | uploaded {p['sent']} | "
                                       f"next send in <={max(0, int(next_flush - now))}s", "green")
        finally:
            sock.close()
            self.psk = None
            self.status("psk", "Stopped", "grey")

    # ---- upstream links
    async def _upstream_service(self, name, host, port, call, password, cmds):
        try:
            await self.upstream(name, host, port, call, password, cmds)
        finally:
            self.status(name, "Stopped", "grey")

    async def upstream(self, name, host, port, call, password, init_cmds):
        backoff = 2
        while True:
            writer = None
            err = "closed"
            try:
                self.status(name, f"Connecting to {host}:{port} ...", "yellow")
                reader, writer = await asyncio.wait_for(asyncio.open_connection(host, port), 10)
                try:
                    sock = writer.get_extra_info("socket")
                    if sock is not None:
                        sock.setsockopt(socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1)
                except OSError:
                    pass
                backoff = 2
                if name == "spider":
                    self.spider = writer
                self.status(name, f"Connected to {host}:{port}, waiting for login prompt ...", "yellow")
                self.emit(("raw", name, "info", f"connected to {host}:{port}"))
                await self._pump(name, reader, writer, host, port, call, password, init_cmds)
            except (OSError, asyncio.TimeoutError, ConnectionError) as e:
                err = str(e) or e.__class__.__name__
            finally:
                if name == "spider":
                    self.spider = None
                if writer is not None:
                    writer.close()
            self.log("warn", f"[{name}] link down: {err}")
            self.emit(("raw", name, "err", f"link down: {err}"))
            self.status(name, f"Down ({err}); retrying in {backoff}s", "red")
            await asyncio.sleep(backoff)
            backoff = min(backoff * 2, 60)

    async def _pump(self, name, reader, writer, host, port, call, password, init_cmds):
        buf = ""
        logged_in = False
        pw_sent = False
        pw_warned = False

        async def do_login(why):
            nonlocal logged_in, buf
            self.emit(("raw", name, "info", f"{why}; sending login {call}"))
            writer.write((call + "\r\n").encode())
            self.emit(("raw", name, "tx", "-> " + call))
            for cmd in init_cmds:
                writer.write((cmd + "\r\n").encode())
                self.emit(("raw", name, "tx", "-> " + cmd))
            await writer.drain()
            logged_in = True
            buf = ""
            self.status(name, f"Connected to {host}:{port} as {call}", "green")
            self.log("info", f"[{name}] logged in as {call}")

        while True:
            try:
                data = await asyncio.wait_for(reader.read(4096), timeout=None if logged_in else 5)
            except asyncio.TimeoutError:
                await do_login("no prompt seen after 5s")
                continue
            if not data:
                raise ConnectionError("remote closed the connection")
            buf += clean(data)
            if not logged_in and PROMPT_RE.search(buf):
                await do_login(f"prompt {buf.strip()[-30:]!r}")
                continue
            if logged_in and PASS_RE.search(buf):
                if password and not pw_sent:
                    writer.write((password + "\r\n").encode())
                    await writer.drain()
                    pw_sent = True
                    buf = ""
                    self.emit(("raw", name, "tx", "-> (password)"))
                    continue
                if not password and not pw_warned:
                    pw_warned = True
                    self.log("warn", f"[{name}] asked for a password but none is configured")
            *lines, buf = buf.split("\n")
            for line in lines:
                line = line.replace("\x07", "").strip()    # Spider appends BEL to spots
                if not line:
                    continue
                self.emit(("raw", name, "rx", line))
                i = line.find("DX de ")                    # tolerate a prompt in front
                if i >= 0:
                    self.handle_spot(name, line[i:])
                elif name == "spider":
                    self.route_reply(line)

    # ---- downstream server
    async def _server_service(self, c):
        try:
            server = await asyncio.start_server(self.client_handler, c["listen_host"], c["listen_port"])
        except OSError as e:
            self.log("error", f"Cannot listen on {c['listen_host']}:{c['listen_port']}: {e}")
            self.status("server", f"Error: {e}", "red")
            return
        self.server = server
        self.publish_clients()
        self.log("info", f"Serving merged feed on {c['listen_host']}:{c['listen_port']}")
        try:
            await asyncio.Event().wait()
        finally:
            self.server = None
            server.close()
            for w in list(self.clients):
                w.close()
            try:
                await asyncio.wait_for(server.wait_closed(), 2)
            except Exception:
                pass
            self.clients.clear()
            self.emit(("clients", []))
            self.status("server", "Stopped", "grey")

    async def client_handler(self, reader, writer):
        peer = "%s:%s" % writer.get_extra_info("peername")[:2]
        call = "?"
        info = None
        try:
            writer.write(b"login: ")
            await writer.drain()
            raw = await asyncio.wait_for(reader.readline(), timeout=60)
            call = clean(raw).strip().upper() or "GUEST"
            info = {"peer": peer, "call": call, "since": time.time(), "cmds": 0}
            self.clients[writer] = info
            self.emit(("client_log", f"{peer} logged in as {call}"))
            node = self.cfg["node_name"]
            writer.write(f"Hello {call}, this is {node} (merged cluster)\r\n"
                         f"{call} de {node} >\r\n".encode())
            await writer.drain()
            self.publish_clients()
            while True:
                raw = await reader.readline()
                if not raw:
                    break
                cmd = clean(raw).strip()
                if not cmd:
                    continue
                if cmd.lower() in ("bye", "quit", "exit", "b"):
                    writer.write(b"73!\r\n")
                    break
                info["cmds"] += 1
                m = SK_CMD_RE.match(cmd)
                if m:                                        # answered locally, not sent to Spider
                    n = max(1, min(200, int(m.group(1) or 20)))
                    lines = self.last_skimmer(n)
                    if lines:
                        text = f"Last {len(lines)} skimmer spot(s), newest first:\r\n" + "\r\n".join(lines) + "\r\n"
                    else:
                        text = "No skimmer spots received yet\r\n"
                    writer.write(text.encode("latin-1", "replace"))
                    self.emit(("client_log", f"{call}: {cmd}  (answered locally)"))
                    continue
                self.emit(("client_log", f"{call}: {cmd}"))
                if self.spider is None or self.spider.is_closing():
                    writer.write(b"Spider link is down, command not sent\r\n")
                    continue
                self.last_cmd_client = writer
                self.last_cmd_time = time.monotonic()
                self.spider.write((cmd + "\r\n").encode("latin-1", "replace"))
                self.emit(("raw", "spider", "tx", f"-> ({call}) {cmd}"))
                self.publish_clients()
        except (OSError, asyncio.TimeoutError, ConnectionError):
            pass
        finally:
            self.clients.pop(writer, None)
            if self.last_cmd_client is writer:
                self.last_cmd_client = None
            writer.close()
            self.emit(("client_log", f"{peer} ({call}) disconnected"))
            self.publish_clients()

    async def stats_task(self):
        while True:
            p = self.psk
            self.emit(("stats", dict(self.stats, clients=len(self.clients),
                                     psk_q=len(p["queue"]) if p else 0,
                                     psk_sent=p["sent"] if p else 0)))
            await asyncio.sleep(1)


class Engine:
    def __init__(self, q):
        self.q = q
        self.thread = None
        self.loop = None
        self.hub = None
        self.ready = threading.Event()

    def boot(self):
        self.thread = threading.Thread(target=self._run, daemon=True)
        self.thread.start()
        self.ready.wait(5)

    def _run(self):
        loop = asyncio.new_event_loop()
        asyncio.set_event_loop(loop)
        self.loop = loop
        self.hub = Hub(self.q.put)
        loop.create_task(self.hub.stats_task())
        self.ready.set()
        try:
            loop.run_forever()
        finally:
            pending = asyncio.all_tasks(loop)
            for t in pending:
                t.cancel()
            loop.run_until_complete(asyncio.gather(*pending, return_exceptions=True))
            loop.close()

    def _call(self, coro):
        return asyncio.run_coroutine_threadsafe(coro, self.loop)

    def start_service(self, name, cfg):
        self._call(self.hub.start_service(name, cfg))

    def stop_service(self, name):
        self._call(self.hub.stop_service(name))

    def shutdown(self):
        try:
            self._call(self.hub.stop_all()).result(timeout=4)
        except Exception:
            pass
        self.loop.call_soon_threadsafe(self.loop.stop)
        self.thread.join(timeout=3)

    def set_filters(self, f):
        self.hub.f = f

    def send_spider(self, cmd):
        self.loop.call_soon_threadsafe(self.hub.send_spider, cmd)

    def show_last_skimmer(self, n):
        self.loop.call_soon_threadsafe(self.hub.show_last_skimmer, n)

    def psk_flush_now(self):
        self.loop.call_soon_threadsafe(self.hub.psk_flush_now)


# ======================================================================
#  GUI
# ======================================================================
COLORS = {"grey": "#9e9e9e", "yellow": "#e0a800", "green": "#2e9e44", "red": "#d32f2f"}
MONO = ("Consolas", 10)


def stamp():
    return time.strftime("%H:%M:%S")


def local_ip():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("10.255.255.255", 1))          # no packet is actually sent
        ip = s.getsockname()[0]
        s.close()
        return ip
    except OSError:
        return "this PC's IP"


class LogView(ttk.Frame):
    """Read-only scrolling text with Pause / Autoscroll / Clear."""

    def __init__(self, master, tags=None, max_lines=3000):
        super().__init__(master)
        self.max_lines = max_lines
        self.pending = deque(maxlen=max_lines)
        self.paused = tk.BooleanVar(value=False)
        self.autoscroll = tk.BooleanVar(value=True)
        bar = ttk.Frame(self)
        bar.pack(side="top", fill="x")
        ttk.Checkbutton(bar, text="Pause", variable=self.paused, command=self._unpause).pack(side="left")
        ttk.Checkbutton(bar, text="Autoscroll", variable=self.autoscroll).pack(side="left", padx=8)
        ttk.Button(bar, text="Clear", command=self.clear).pack(side="left")
        body = ttk.Frame(self)
        body.pack(side="top", fill="both", expand=True)
        self.text = tk.Text(body, wrap="none", font=MONO, state="disabled", height=12)
        ys = ttk.Scrollbar(body, orient="vertical", command=self.text.yview)
        xs = ttk.Scrollbar(body, orient="horizontal", command=self.text.xview)
        self.text.configure(yscrollcommand=ys.set, xscrollcommand=xs.set)
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)
        self.text.grid(row=0, column=0, sticky="nsew")
        ys.grid(row=0, column=1, sticky="ns")
        xs.grid(row=1, column=0, sticky="ew")
        for name, opts in (tags or {}).items():
            self.text.tag_configure(name, **opts)

    def add(self, line, tag=None):
        if self.paused.get():
            self.pending.append((line, tag))
        else:
            self._insert(line, tag)

    def _insert(self, line, tag):
        t = self.text
        t.configure(state="normal")
        t.insert("end", line + "\n", (tag,) if tag else ())
        excess = int(t.index("end-1c").split(".")[0]) - 1 - self.max_lines
        if excess > 0:
            t.delete("1.0", f"{excess + 1}.0")
        t.configure(state="disabled")
        if self.autoscroll.get():
            t.see("end")

    def _unpause(self):
        if not self.paused.get():
            while self.pending:
                self._insert(*self.pending.popleft())

    def clear(self):
        self.pending.clear()
        self.text.configure(state="normal")
        self.text.delete("1.0", "end")
        self.text.configure(state="disabled")


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("KF8I DX Cluster Merge")
        self.geometry("1040x740")
        self.minsize(860, 600)
        self.q = queue.Queue()
        self.engine = Engine(self.q)
        self.cfg = load_settings()
        self.vars = {}
        self.locked = {s: [] for s in SERVICES}
        self.lights = {}
        self.svc_btns = {}
        self.running = {s: False for s in SERVICES}

        self._build_top()
        nb = ttk.Notebook(self)
        nb.pack(fill="both", expand=True, padx=6, pady=(0, 6))
        self.nb = nb
        self._build_settings(self._tab("Settings"))
        self._build_feed(self._tab("Merged feed"))
        self._build_spider(self._tab("DXSpider"))
        self._build_skimmer(self._tab("CW Skimmer"))
        self._build_clients(self._tab("Clients"))
        self._build_log(self._tab("Log"))

        for k in FILTER_KEYS:
            self.vars[k].trace_add("write", lambda *a: self.push_filters())
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self.engine.boot()
        self.after(100, self.poll)
        if self.cfg["autostart"]:
            self.after(500, self.start_all)

    def _tab(self, title):
        f = ttk.Frame(self.nb, padding=4)
        self.nb.add(f, text=title)
        return f

    # ------------------------------------------------------------ top bar
    def _build_top(self):
        top = ttk.Frame(self, padding=(8, 8, 8, 4))
        top.pack(fill="x")
        grid = ttk.Frame(top)
        grid.pack(side="left", fill="x", expand=True)
        grid.columnconfigure(4, weight=1)
        for r, key in enumerate(SERVICES):
            dot = tk.Label(grid, text="\u25cf", fg=COLORS["grey"], font=("Segoe UI", 13))
            dot.grid(row=r, column=0)
            ttk.Label(grid, text=TITLES[key], width=14, font=("Segoe UI", 9, "bold")).grid(
                row=r, column=1, sticky="w")
            b1 = ttk.Button(grid, text="Start", width=6, command=lambda k=key: self.start_service(k))
            b2 = ttk.Button(grid, text="Stop", width=6, state="disabled",
                            command=lambda k=key: self.stop_service(k))
            b1.grid(row=r, column=2, padx=2)
            b2.grid(row=r, column=3, padx=2)
            txt = ttk.Label(grid, text="Stopped")
            txt.grid(row=r, column=4, sticky="w", padx=8)
            self.lights[key] = (dot, txt)
            self.svc_btns[key] = (b1, b2)

        allf = ttk.Frame(top)
        allf.pack(side="left", padx=10, anchor="n")
        ttk.Button(allf, text="Start all", width=10, command=self.start_all).pack(pady=2)
        ttk.Button(allf, text="Stop all", width=10, command=self.stop_all).pack(pady=2)

        self.stats_var = tk.StringVar(value="")
        ttk.Label(top, textvariable=self.stats_var, justify="left", font=MONO).pack(side="right", anchor="n")

    def set_light(self, which, text, color):
        dot, lbl = self.lights[which]
        dot.configure(fg=COLORS.get(color, COLORS["grey"]))
        lbl.configure(text=text)

    # ----------------------------------------------------------- settings
    def field(self, parent, row, label, key, width, show=None, svc=None):
        ttk.Label(parent, text=label).grid(row=row, column=0, sticky="w", pady=2)
        var = tk.StringVar(value=str(self.cfg[key]))
        self.vars[key] = var
        e = ttk.Entry(parent, textvariable=var, width=width, show=show or "")
        e.grid(row=row, column=1, sticky="w", padx=6, pady=2)
        if svc:
            self.locked[svc].append(e)
        return e

    def check(self, parent, row, label, key, svc=None, colspan=2):
        var = tk.BooleanVar(value=bool(self.cfg[key]))
        self.vars[key] = var
        c = ttk.Checkbutton(parent, text=label, variable=var)
        c.grid(row=row, column=0, columnspan=colspan, sticky="w", pady=2)
        if svc:
            self.locked[svc].append(c)
        return c

    def hint(self, parent, row, text):
        ttk.Label(parent, foreground="#666", wraplength=340, justify="left", text=text).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=(6, 0))

    def _build_settings(self, tab):
        tab.columnconfigure(0, weight=1)
        tab.columnconfigure(1, weight=1)

        sp = ttk.LabelFrame(tab, text="DXSpider node (upstream)", padding=8)
        sp.grid(row=0, column=0, sticky="nsew", padx=6, pady=6)
        self.field(sp, 0, "Host / IP", "spider_host", 22, svc="spider")
        self.field(sp, 1, "Port", "spider_port", 8, svc="spider")
        self.field(sp, 2, "Login callsign", "spider_call", 14, svc="spider")
        self.field(sp, 3, "Password (if any)", "spider_password", 14, show="*", svc="spider")
        ttk.Label(sp, text="Commands after login\n(one per line)").grid(row=4, column=0, sticky="nw", pady=2)
        self.cmd_text = tk.Text(sp, width=26, height=4, font=MONO)
        self.cmd_text.grid(row=4, column=1, sticky="w", padx=6, pady=2)
        self.cmd_text.insert("1.0", self.cfg["spider_cmds"])
        self.locked["spider"].append(self.cmd_text)
        self.hint(sp, 5, "Use a different SSID than the node itself (node KF8I-3, login KF8I-5). "
                         "The call may need set/register on the node.")

        sk = ttk.LabelFrame(tab, text="CW Skimmer (upstream)", padding=8)
        sk.grid(row=0, column=1, sticky="nsew", padx=6, pady=6)
        self.field(sk, 0, "Host / IP", "skimmer_host", 22, svc="skimmer")
        self.field(sk, 1, "Telnet port", "skimmer_port", 8, svc="skimmer")
        self.field(sk, 2, "Login callsign", "skimmer_call", 14, svc="skimmer")
        self.hint(sk, 3, "In CW Skimmer enable Config > Telnet; Windows Firewall on the Skimmer PC "
                         "must allow the port.")

        sv = ttk.LabelFrame(tab, text="Merged server (N1MM connects here)", padding=8)
        sv.grid(row=1, column=0, sticky="nsew", padx=6, pady=6)
        self.field(sv, 0, "Listen address", "listen_host", 16, svc="server")
        self.field(sv, 1, "Listen port", "listen_port", 8, svc="server")
        self.field(sv, 2, "Node name", "node_name", 14, svc="server")
        self.hint(sv, 3, f"In N1MM add a telnet cluster pointing at {local_ip()}:<listen port> "
                         "(allow it in Windows Firewall). Type  sh/skimmer 20  in N1MM's telnet "
                         "window for the last 20 skimmer spots.")

        fl = ttk.LabelFrame(tab, text="Filters (apply immediately, even while running)", padding=8)
        fl.grid(row=1, column=1, sticky="nsew", padx=6, pady=6)
        self.field(fl, 0, "Dupe window (sec)", "dedupe_window", 8)
        self.field(fl, 1, "Dupe freq tolerance (kHz)", "dedupe_khz", 8)
        self.check(fl, 2, "Drop skimmer spots below SNR (dB):", "min_snr_on", colspan=1)
        var = tk.StringVar(value=str(self.cfg["min_snr"]))
        self.vars["min_snr"] = var
        ttk.Entry(fl, textvariable=var, width=6).grid(row=2, column=1, sticky="w", padx=6)
        self.check(fl, 3, "Tag comments with [SK] / [CL]", "tag")

        ps = ttk.LabelFrame(tab, text="PSK Reporter upload (your skimmer's decodes only)", padding=8)
        ps.grid(row=2, column=0, sticky="nsew", padx=6, pady=6)
        self.check(ps, 0, "Include in \"Start all\"", "psk_enabled")
        self.field(ps, 1, "Receiver callsign", "psk_call", 14, svc="psk")
        self.field(ps, 2, "Receiver grid locator", "psk_locator", 10, svc="psk")
        self.field(ps, 3, "Antenna description", "psk_antenna", 26, svc="psk")
        self.field(ps, 4, "Re-report same call/band (min)", "psk_repeat_min", 6, svc="psk")
        self.field(ps, 5, "Send interval (sec, min 300)", "psk_interval", 6, svc="psk")
        self.check(ps, 6, "Test mode (port 14739, interval min 30 s)", "psk_test", svc="psk")
        ttk.Button(ps, text="Send queued spots now (test mode only)",
                   command=self.engine_flush).grid(row=7, column=0, columnspan=2, sticky="w", pady=2)
        self.hint(ps, 8, "Uploads only spots from the CW Skimmer link, never DXSpider spots. "
                         "Test packets show at pskreporter.info/cgi-bin/psk-analysis.pl")

        gen = ttk.LabelFrame(tab, text="General", padding=8)
        gen.grid(row=2, column=1, sticky="nsew", padx=6, pady=6)
        self.check(gen, 0, "Start all services when this program opens", "autostart")
        ttk.Button(gen, text="Save settings", command=self.save_now).grid(row=1, column=0, sticky="w", pady=6)

    def engine_flush(self):
        self.engine.psk_flush_now()

    # ------------------------------------------------------------- tabs
    def _build_feed(self, tab):
        ttk.Label(tab, text="Spots as sent to N1MM (green = DXSpider, blue = CW Skimmer; "
                            "duplicates and filtered spots are not shown)").pack(anchor="w")
        self.feed = LogView(tab, tags={"spider": {"foreground": "#1b7f3b"},
                                       "skimmer": {"foreground": "#0b5cad"}}, max_lines=5000)
        self.feed.pack(fill="both", expand=True)

    def _build_spider(self, tab):
        self.spider_view = LogView(tab, tags={"tx": {"foreground": "#7b1fa2"},
                                              "info": {"foreground": "#757575"},
                                              "err": {"foreground": "#d32f2f"}})
        self.spider_view.pack(fill="both", expand=True)
        row = ttk.Frame(tab)
        row.pack(fill="x", pady=(4, 0))
        ttk.Label(row, text="Send to Spider:").pack(side="left")
        self.cmd_var = tk.StringVar()
        ent = ttk.Entry(row, textvariable=self.cmd_var)
        ent.pack(side="left", fill="x", expand=True, padx=6)
        ent.bind("<Return>", lambda e: self.send_cmd())
        ttk.Button(row, text="Send", command=self.send_cmd).pack(side="left")

    def _build_skimmer(self, tab):
        self.skimmer_view = LogView(tab, tags={"tx": {"foreground": "#7b1fa2"},
                                               "info": {"foreground": "#757575"},
                                               "err": {"foreground": "#d32f2f"}})
        self.skimmer_view.pack(fill="both", expand=True)
        row = ttk.Frame(tab)
        row.pack(fill="x", pady=(4, 0))
        ttk.Label(row, text="Show last").pack(side="left")
        self.last_n = tk.StringVar(value="20")
        ttk.Entry(row, textvariable=self.last_n, width=5).pack(side="left", padx=4)
        ttk.Button(row, text="skimmer spots", command=self.show_last).pack(side="left")

    def _build_clients(self, tab):
        cols = ("address", "call", "since", "cmds")
        self.tree = ttk.Treeview(tab, columns=cols, show="headings", height=6)
        names = {"address": "Address", "call": "Login call", "since": "Connected", "cmds": "Commands"}
        for c, w in zip(cols, (200, 120, 100, 80)):
            self.tree.heading(c, text=names[c])
            self.tree.column(c, width=w, anchor="w")
        self.tree.pack(fill="x")
        ttk.Label(tab, text="Client activity").pack(anchor="w", pady=(8, 0))
        self.client_view = LogView(tab)
        self.client_view.pack(fill="both", expand=True)

    def _build_log(self, tab):
        self.log_view = LogView(tab, tags={"warn": {"foreground": "#b26a00"},
                                           "error": {"foreground": "#d32f2f"}})
        self.log_view.pack(fill="both", expand=True)

    # ---------------------------------------------------------- settings io
    def collect(self, keys=None):
        cfg = dict(self.cfg)
        for k, default in DEFAULTS.items():
            if keys is not None and k not in keys:
                continue
            if k == "spider_cmds":
                cfg[k] = self.cmd_text.get("1.0", "end").strip()
                continue
            v = self.vars[k].get()
            if isinstance(default, bool):
                cfg[k] = bool(v)
            elif isinstance(default, int):
                cfg[k] = int(float(str(v).strip()))
            elif isinstance(default, float):
                cfg[k] = float(str(v).strip())
            else:
                cfg[k] = str(v).strip()
        return cfg

    def save_now(self):
        try:
            self.cfg = self.collect()
        except ValueError as e:
            messagebox.showerror("Bad setting", f"Check the numeric fields.\n{e}")
            return
        save_settings(self.cfg)
        self.log_view.add(f"{stamp()} settings saved to {SETTINGS_FILE}", None)

    def push_filters(self):
        try:
            self.engine.set_filters(filters_from(self.collect(FILTER_KEYS)))
        except (ValueError, AttributeError):
            pass                                     # half-typed number / engine not up yet

    def validate(self, cfg, svc):
        def need(*keys):
            for k in keys:
                if not str(cfg[k]).strip():
                    return f"{k.replace('_', ' ')} is empty"
            return None

        def port(k):
            return None if 1 <= cfg[k] <= 65535 else f"{k.replace('_', ' ')} must be 1-65535"

        if svc == "spider":
            return need("spider_host", "spider_call") or port("spider_port")
        if svc == "skimmer":
            return need("skimmer_host", "skimmer_call") or port("skimmer_port")
        if svc == "server":
            return need("listen_host") or port("listen_port")
        if svc == "psk":
            if not LOC_RE.match(cfg["psk_locator"]):
                return "PSK locator must look like EN70 or EN70va"
            if cfg["psk_repeat_min"] < 1 or cfg["psk_interval"] < 30:
                return "PSK repeat must be >= 1 min and interval >= 30 s"
            return need("psk_call")
        return None

    # ------------------------------------------------------------- actions
    def _cfg_or_error(self):
        try:
            return self.collect()
        except ValueError as e:
            messagebox.showerror("Bad setting", f"Check the numeric fields.\n{e}")
            return None

    def start_service(self, svc):
        if self.running[svc]:
            return
        cfg = self._cfg_or_error()
        if cfg is None:
            return
        err = self.validate(cfg, svc)
        if err:
            messagebox.showerror(f"Cannot start {TITLES[svc]}", err)
            self.nb.select(0)
            return
        self.cfg = cfg
        save_settings(cfg)
        self.svc_btns[svc][0].state(["disabled"])
        self.engine.start_service(svc, cfg)

    def stop_service(self, svc):
        self.svc_btns[svc][1].state(["disabled"])
        self.engine.stop_service(svc)

    def start_all(self):
        cfg = self._cfg_or_error()
        if cfg is None:
            return
        todo = [s for s in SERVICES if not self.running[s] and (s != "psk" or cfg["psk_enabled"])]
        for s in todo:
            err = self.validate(cfg, s)
            if err:
                messagebox.showerror(f"Cannot start {TITLES[s]}", err)
                self.nb.select(0)
                return
        self.cfg = cfg
        save_settings(cfg)
        for s in todo:
            self.svc_btns[s][0].state(["disabled"])
            self.engine.start_service(s, cfg)

    def stop_all(self):
        for s in SERVICES:
            if self.running[s]:
                self.stop_service(s)

    def send_cmd(self):
        cmd = self.cmd_var.get().strip()
        if not cmd:
            return
        if not self.running["spider"]:
            self.spider_view.add(f"{stamp()} DXSpider service is not running", "err")
            return
        self.engine.send_spider(cmd)
        self.cmd_var.set("")

    def show_last(self):
        try:
            n = max(1, min(200, int(self.last_n.get())))
        except ValueError:
            n = 20
        self.engine.show_last_skimmer(n)

    def on_close(self):
        try:
            self.cfg = self.collect()
            save_settings(self.cfg)
        except ValueError:
            pass
        self.engine.shutdown()
        self.destroy()

    # --------------------------------------------------------- event pump
    def poll(self):
        for _ in range(500):
            try:
                ev = self.q.get_nowait()
            except queue.Empty:
                break
            self.dispatch(ev)
        self.after(100, self.poll)

    def dispatch(self, ev):
        kind = ev[0]
        if kind == "spot":
            self.feed.add(ev[2], ev[1])
        elif kind == "raw":
            _, name, tag, text = ev
            view = self.spider_view if name == "spider" else self.skimmer_view
            view.add(f"{stamp()} {text}", tag)
        elif kind == "log":
            self.log_view.add(f"{stamp()} {ev[1].upper():5} {ev[2]}", ev[1] if ev[1] != "info" else None)
        elif kind == "status":
            self.set_light(ev[1], ev[2], ev[3])
        elif kind == "svc":
            _, name, running = ev
            self.running[name] = running
            b1, b2 = self.svc_btns[name]
            b1.state(["disabled" if running else "!disabled"])
            b2.state(["!disabled" if running else "disabled"])
            for w in self.locked[name]:
                w.configure(state="disabled" if running else "normal")
        elif kind == "stats":
            s = ev[1]
            self.stats_var.set(
                f"Spider spots : {s['spider']:>7}\nSkimmer spots: {s['skimmer']:>7}\n"
                f"Duplicates   : {s['dup']:>7}   Low SNR: {s['snr']}\n"
                f"Sent to N1MM : {s['sent']:>7}   Clients: {s['clients']}\n"
                f"PSK queued   : {s['psk_q']:>7}   Uploaded: {s['psk_sent']}")
        elif kind == "clients":
            self.tree.delete(*self.tree.get_children())
            for row in ev[1]:
                self.tree.insert("", "end", values=row)
        elif kind == "client_log":
            self.client_view.add(f"{stamp()} {ev[1]}")


def main():
    try:                                              # crisp text on high-DPI Windows
        import ctypes
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass
    App().mainloop()


if __name__ == "__main__":
	main()