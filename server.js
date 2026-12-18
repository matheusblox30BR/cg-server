'use strict';
/*
  cg-server — Chicago Gangs 3D multiplayer server (WebSocket, free-for-all PvP).
  Run: npm install && npm start      (Render: Build "npm install", Start "npm start")
  Env: PORT (Render sets it), MAX_PLAYERS (per room, default 12), ALLOWED_ORIGINS (comma list, optional),
       MAX_SPEED (m/s movement check, default 16).

  PROTOCOL (JSON text frames). Coordinates are the game's world units; y = FEET height (0 on the ground).

  client -> server
    {t:'join', name, room?}                                   first message; room defaults to "main"
    {t:'state', x,y,z, yaw,pitch, w, cr, sp, hol, ex}         ~20-30/s; ex = waist | emote<<1 | outfit<<3 | mask<<6 | mag<<7 | device<<8; w=weapon index 0..4, cr/sp/hol = 0|1
    {t:'shoot', w, ox,oy,oz, dx,dy,dz, wd?}                   wd = distance to the first wall along the centre ray
                                                              measured by the client (server has no map geometry)
  server -> client
    {t:'welcome', id, cfg, players:[{id,name,x,y,z,yaw,pitch,w,cr,sp,hol,alive,k,d}]}
    {t:'join', p:{...}}  {t:'leave', id}
    {t:'snap', n, s:[[id,x,y,z,yaw,pitch,w,flags,alive,ex],...]}  20 Hz; flags = cr | sp<<1 | hol<<2
    {t:'shot', id, w, ox,oy,oz, dx,dy,dz}                      muzzle/tracer/sound for everyone except the shooter
    {t:'hit', v, by, hp, head, px,py,pz}                       impact blood burst; hp = victim's hp after the hit
    {t:'died', by, byName, w, head, respawnMs, screen:'blood'} ONLY to the victim -> red, blood-covered screen
    {t:'death', v, by, w, head, pt:{x,y,z}, dir:{x,y,z}, pw, pos:{x,y,z}, yaw, vel:{x,z},
                agony:false, bleed:false}                      to everyone: start the victim's ragdoll fall
                                                              (no agony loop, no continuous bleeding, no pool)
    {t:'score', id, k, d}
    {t:'respawn', id, x,y,z, hp, protMs}                       victim must teleport there (also clears ragdoll)
    {t:'correct', x,y,z}                                       your state was rejected; snap back to this position
    {t:'error', m}
*/
const http = require('http');
const { WebSocketServer, WebSocket } = require('ws');

/* ---- values taken from Chicago_Gangs_3D.html ---- */
const GAME = {
  hp: 100,                                   // pl.hp
  respawnMs: 3000,                           // hurt(): setTimeout(..., 3000)
  headMult: 2,                               // head mesh userData.h = 2; torso and limbs = 1
  range: 180,                                // ray.far in shoot()
  bounds: { x0: -295, x1: 318, z0: -295, z1: 295 }, // col()
  interiorZ: 600,                            // col(): p.z > 600 means interior
  spawns: [{ x: 27, z: 30 }]                 // the only respawn point the game defines; add more here
};
const WEAPONS = [ // W[] in the game (d=damage, r=seconds between shots, sp=spread, p=pellets)
  { n: 'Pistola',  d: 28, r: .35, sp: .01,  p: 1 },
  { n: 'SMG',      d: 14, r: .08, sp: .03,  p: 1 },
  { n: 'Escopeta', d: 11, r: .9,  sp: .09,  p: 8 },
  { n: 'Fuzil',    d: 26, r: .11, sp: .012, p: 1 },
  { n: 'Draco',    d: 20, r: .11, sp: .035, p: 1 },
  { n: 'AR-15',    d: 22, r: .085, sp: .022, p: 1 }
];

/* ---- server tuning, NOT from the game (uncalibrated) ---- */
const TUNE = {
  tickHz: 20,
  maxSpeed: +process.env.MAX_SPEED || 16,    // m/s horizontal, generous
  moveSlack: 1.5,                            // extra metres allowed per state message
  originTol: 8,                              // shot origin may be this far from the player (third-person camera)
  fireTol: .8,                               // accept shots up to 20% earlier than the weapon rate
  wallSlack: .75,                            // hit must be within client wall distance + this
  capR: .35, hStand: 1.8, hCrouch: 1.35, headH: .3,
  spawnJitter: 3, spawnProtMs: 2000,
  historyMs: 1000, maxRewindMs: 300, interpMs: 100,
  msgBurst: 120, msgPerSec: 120,
  maxPerIp: 4, joinTimeoutMs: 10000, maxViolations: 200
};

const PORT = +process.env.PORT || 3000;
const MAX_PLAYERS = +process.env.MAX_PLAYERS || 12;
const ORIGINS = (process.env.ALLOWED_ORIGINS || '').split(',').map(s => s.trim()).filter(Boolean);

const rooms = new Map();   // name -> { name, players: Map(id -> P) }
const ipCount = new Map();
let nextId = 1, tickN = 0;

const num = v => (typeof v === 'number' && Number.isFinite(v)) ? v : null;
const r2 = v => Math.round(v * 100) / 100;
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const inside = z => z > GAME.interiorZ;

function send(ws, o) { if (ws.readyState === WebSocket.OPEN) { try { ws.send(typeof o === 'string' ? o : JSON.stringify(o)); } catch (e) {} } }
function bcast(room, o, exceptId) { const s = JSON.stringify(o); for (const p of room.players.values()) if (p.id !== exceptId) send(p.ws, s); }
const pub = p => ({ id: p.id, name: p.name, x: r2(p.x), y: r2(p.y), z: r2(p.z), yaw: r2(p.yaw), pitch: r2(p.pitch), w: p.w, cr: p.cr, sp: p.sp, hol: p.hol, ex: p.ex, alive: p.alive ? 1 : 0, k: p.k, d: p.d });

/* ---- geometry ---- */
// Ray vs vertical capped cylinder (feet y0 .. top y1, radius r). Returns distance t >= 0 or -1.
function rayCyl(ox, oy, oz, dx, dy, dz, cx, cz, y0, y1, r) {
  let best = -1;
  const px = ox - cx, pz = oz - cz, a = dx * dx + dz * dz, c = px * px + pz * pz - r * r;
  if (a > 1e-9) {
    const b = 2 * (px * dx + pz * dz), disc = b * b - 4 * a * c;
    if (disc >= 0) {
      const sq = Math.sqrt(disc);
      for (const t of [(-b - sq) / (2 * a), (-b + sq) / (2 * a)]) {
        if (t >= 0) { const y = oy + dy * t; if (y >= y0 && y <= y1) { best = t; break; } }
      }
    }
  }
  if (Math.abs(dy) > 1e-9) {
    for (const yc of [y1, y0]) {
      const t = (yc - oy) / dy;
      if (t >= 0 && (best < 0 || t < best)) { const x = px + dx * t, z = pz + dz * t; if (x * x + z * z <= r * r) best = t; }
    }
  }
  return best;
}
// Same spread construction as the game's top-down branch in shoot(): each axis offset by (rand-.5)*sp*2.
function spreadDir(d, sp) {
  const x = d.x + (Math.random() - .5) * sp * 2, y = d.y + (Math.random() - .5) * sp * 2, z = d.z + (Math.random() - .5) * sp * 2;
  const l = Math.hypot(x, y, z) || 1; return { x: x / l, y: y / l, z: z / l };
}
// Position of player q at time tms (lag compensation), linear between recorded states.
function posAt(q, tms) {
  const h = q.hist; if (!h.length || tms >= h[h.length - 1].t) return { x: q.x, y: q.y, z: q.z, cr: q.cr };
  if (tms <= h[0].t) return h[0];
  for (let i = h.length - 1; i > 0; i--) {
    if (h[i - 1].t <= tms) { const a = h[i - 1], b = h[i], f = (tms - a.t) / ((b.t - a.t) || 1); return { x: a.x + (b.x - a.x) * f, y: a.y + (b.y - a.y) * f, z: a.z + (b.z - a.z) * f, cr: b.cr }; }
  }
  return h[0];
}

/* ---- players / rooms ---- */
function pickSpawn() {
  const s = GAME.spawns[Math.floor(Math.random() * GAME.spawns.length)], a = Math.random() * 6.2832, d = Math.random() * TUNE.spawnJitter;
  return { x: s.x + Math.cos(a) * d, z: s.z + Math.sin(a) * d };
}
function placeAtSpawn(p, now) {
  const s = pickSpawn(); p.x = s.x; p.y = 0; p.z = s.z; p.vx = p.vz = 0; p.hp = GAME.hp; p.alive = true;
  p.hist = []; p.lastStateAt = now; p.protUntil = now + TUNE.spawnProtMs; p.tpUntil = now + 800;
}
function cleanName(v, id) { const n = String(v || '').replace(/[^\p{L}\p{N} _.-]/gu, '').trim().slice(0, 16); return n || 'Player' + id; }

function onJoin(p, m) {
  if (p.joined) return;
  const rn = (typeof m.room === 'string' && /^[A-Za-z0-9_-]{1,24}$/.test(m.room)) ? m.room : 'main';
  let room = rooms.get(rn); if (!room) { room = { name: rn, players: new Map() }; rooms.set(rn, room); }
  if (room.players.size >= MAX_PLAYERS) { send(p.ws, { t: 'error', m: 'room full' }); p.ws.close(1013, 'room full'); return; }
  p.joined = true; p.room = room; p.name = cleanName(m.name, p.id);
  placeAtSpawn(p, Date.now()); room.players.set(p.id, p);
  send(p.ws, { t: 'welcome', id: p.id, cfg: { hp: GAME.hp, respawnMs: GAME.respawnMs, tickHz: TUNE.tickHz, bounds: GAME.bounds, maxPlayers: MAX_PLAYERS }, players: [...room.players.values()].map(pub) });
  bcast(room, { t: 'join', p: pub(p) }, p.id);
}

function onState(p, m) {
  if (!p.alive) return;
  const x = num(m.x), y = num(m.y), z = num(m.z), yaw = num(m.yaw), pitch = num(m.pitch);
  if (x === null || y === null || z === null || yaw === null || pitch === null) return;
  if (Math.abs(x) > 5000 || Math.abs(z) > 5000 || y < -20 || y > 500) return;
  const now = Date.now(); let nx = x, nz = z;
  const ins = inside(z), wasIns = inside(p.z);
  if (!ins) { nx = clamp(nx, GAME.bounds.x0, GAME.bounds.x1); nz = clamp(nz, GAME.bounds.z0, GAME.bounds.z1); }
  const dt = clamp(now - p.lastStateAt, 1, 2000);
  if (now > p.tpUntil && ins === wasIns && Math.hypot(nx - p.x, nz - p.z) > TUNE.maxSpeed * dt / 1000 + TUNE.moveSlack) {
    if (++p.viol > TUNE.maxViolations) { p.ws.close(1008, 'movement'); return; }
    send(p.ws, { t: 'correct', x: r2(p.x), y: r2(p.y), z: r2(p.z) }); return;
  }
  p.vx = clamp((nx - p.x) / dt * 1000, -12, 12); p.vz = clamp((nz - p.z) / dt * 1000, -12, 12);
  p.x = nx; p.y = y; p.z = nz; p.yaw = yaw; p.pitch = pitch; p.lastStateAt = now;
  const w = num(m.w); p.w = (w !== null && WEAPONS[w | 0]) ? (w | 0) : p.w;
  p.ex = (num(m.ex) | 0) & 1023; p.cr = m.cr ? 1 : 0; p.sp = m.sp ? 1 : 0; p.hol = m.hol ? 1 : 0;
  p.hist.push({ t: now, x: nx, y, z: nz, cr: p.cr });
  while (p.hist.length && p.hist[0].t < now - TUNE.historyMs) p.hist.shift();
}

function onShoot(p, m) {
  if (!p.alive) return;
  const wi = num(m.w), W = wi !== null ? WEAPONS[wi | 0] : null; if (!W) return;
  const now = Date.now(); if (now - p.lastShot < W.r * 1000 * TUNE.fireTol) return;
  const ox = num(m.ox), oy = num(m.oy), oz = num(m.oz); let dx = num(m.dx), dy = num(m.dy), dz = num(m.dz);
  if (ox === null || oy === null || oz === null || dx === null || dy === null || dz === null) return;
  const dl = Math.hypot(dx, dy, dz); if (dl < 1e-6) return; dx /= dl; dy /= dl; dz /= dl;
  if (Math.hypot(ox - p.x, oz - p.z) > TUNE.originTol || Math.abs(oy - p.y) > TUNE.originTol) return;
  p.lastShot = now; p.w = wi | 0;
  const wd = clamp(num(m.wd) === null ? GAME.range : m.wd, 0, GAME.range), maxT = Math.min(GAME.range, wd + TUNE.wallSlack);
  bcast(p.room, { t: 'shot', id: p.id, w: wi | 0, ox: r2(ox), oy: r2(oy), oz: r2(oz), dx: r2(dx), dy: r2(dy), dz: r2(dz) }, p.id);
  const rew = clamp(p.rtt / 2 + TUNE.interpMs, 0, TUNE.maxRewindMs), at = now - rew, ins = inside(p.z), hits = new Map();
  const targets = [];
  for (const q of p.room.players.values()) {
    if (q === p || !q.alive || now < q.protUntil || inside(q.z) !== ins) continue;
    targets.push([q, posAt(q, at)]);
  }
  for (let i = 0; i < W.p; i++) {
    const d = W.p > 1 || W.sp > 0 ? spreadDir({ x: dx, y: dy, z: dz }, W.sp) : { x: dx, y: dy, z: dz };
    let bt = -1, bq = null, bpos = null;
    for (const [q, pos] of targets) {
      const h = pos.cr ? TUNE.hCrouch : TUNE.hStand, t = rayCyl(ox, oy, oz, d.x, d.y, d.z, pos.x, pos.z, pos.y, pos.y + h, TUNE.capR);
      if (t >= 0 && t <= maxT && (bt < 0 || t < bt)) { bt = t; bq = q; bpos = pos; }
    }
    if (!bq) continue;
    const hy = oy + d.y * bt, head = hy >= bpos.y + (bpos.cr ? TUNE.hCrouch : TUNE.hStand) - TUNE.headH;
    let r = hits.get(bq.id);
    if (!r) { r = { q: bq, dmg: 0, head: false, pt: { x: ox + d.x * bt, y: hy, z: oz + d.z * bt }, dir: d }; hits.set(bq.id, r); }
    r.dmg += W.d * (head ? GAME.headMult : 1); if (head) r.head = true;
  }
  for (const r of hits.values()) applyDamage(p, r.q, r.dmg, r.head, wi | 0, r.pt, r.dir);
}

// gangue: o primeiro jogador da sala é o host e simula os NPCs
function hostOf(room) { return room.players.values().next().value; }
function onNpc(p, m) {
  if (hostOf(p.room) !== p || !Array.isArray(m.l) || m.l.length > 32 || !Array.isArray(m.s) || !Array.isArray(m.k)) return;
  bcast(p.room, { t: 'npc', l: m.l, s: m.s, k: m.k }, p.id);
  for (const e of m.s.slice(0, 32)) {
    if (!Array.isArray(e) || !e[2]) continue;
    const v = p.room.players.get(e[1]), dmg = clamp(num(e[3]) || 0, 0, 12);
    if (v && Date.now() >= v.protUntil) applyDamage({ id: 0, name: 'Gangue', k: 0 }, v, dmg, false, 0, { x: v.x, y: 1.2, z: v.z }, { x: 0, y: 0, z: 1 });
  }
}
setInterval(() => { for (const room of rooms.values()) { const h = hostOf(room); for (const p of room.players.values()) send(p.ws, { t: 'host', h: p === h }); } }, 1000);

function applyDamage(att, v, dmg, head, w, pt, dir) {
  if (!v.alive) return;
  v.hp = Math.max(0, v.hp - dmg);
  bcast(v.room, { t: 'hit', v: v.id, by: att.id, hp: v.hp, head, px: r2(pt.x), py: r2(pt.y), pz: r2(pt.z) });
  if (v.hp > 0) return;
  v.alive = false; v.d++; if (att !== v) att.k++; v.respawnAt = Date.now() + GAME.respawnMs;
  send(v.ws, { t: 'died', by: att.id, byName: att.name, w, head, respawnMs: GAME.respawnMs, screen: 'blood' });
  bcast(v.room, { t: 'death', v: v.id, by: att.id, w, head, pt: { x: r2(pt.x), y: r2(pt.y), z: r2(pt.z) }, dir: { x: r2(dir.x), y: r2(dir.y), z: r2(dir.z) }, pw: Math.round(dmg),
    pos: { x: r2(v.x), y: r2(v.y), z: r2(v.z) }, yaw: r2(v.yaw), vel: { x: r2(v.vx), z: r2(v.vz) }, agony: false, bleed: false });
  bcast(v.room, { t: 'score', id: v.id, k: v.k, d: v.d });
  if (att !== v && att.id) bcast(v.room, { t: 'score', id: att.id, k: att.k, d: att.d });
}

function tick() {
  const now = Date.now(); tickN++;
  for (const room of rooms.values()) {
    for (const p of room.players.values()) {
      if (!p.alive && now >= p.respawnAt) {
        placeAtSpawn(p, now);
        bcast(room, { t: 'respawn', id: p.id, x: r2(p.x), y: 0, z: r2(p.z), hp: p.hp, protMs: TUNE.spawnProtMs });
      }
    }
    if (room.players.size < 2 && tickN % TUNE.tickHz) continue;   // lone player: snapshot once per second
    const s = JSON.stringify({ t: 'snap', n: tickN, s: [...room.players.values()].map(p => [p.id, r2(p.x), r2(p.y), r2(p.z), r2(p.yaw), r2(p.pitch), p.w, p.cr | p.sp << 1 | p.hol << 2, p.alive ? 1 : 0, p.ex]) });
    for (const p of room.players.values()) send(p.ws, s);
  }
}

/* ---- http + websocket ---- */
const server = http.createServer((req, res) => {
  if (req.url === '/' || req.url === '/healthz') {
    let n = 0; for (const r of rooms.values()) n += r.players.size;
    res.writeHead(200, { 'Content-Type': 'application/json', 'Cache-Control': 'no-store' });
    res.end(JSON.stringify({ name: 'cg-server', ok: true, players: n, rooms: rooms.size, uptime: Math.round(process.uptime()) }));
  } else { res.writeHead(404); res.end(); }
});
const wss = new WebSocketServer({ server, maxPayload: 4096, perMessageDeflate: false });

wss.on('connection', (ws, req) => {
  const origin = req.headers.origin;
  if (ORIGINS.length && !ORIGINS.includes(origin)) { ws.close(1008, 'origin'); return; }
  const ip = String(req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();
  const c = (ipCount.get(ip) || 0) + 1; if (c > TUNE.maxPerIp) { ws.close(1013, 'too many connections'); return; } ipCount.set(ip, c);
  const p = { id: nextId++, ws, ip, joined: false, room: null, name: '', x: 0, y: 0, z: 0, yaw: 0, pitch: 0, w: 0, cr: 0, sp: 0, hol: 0, ex: 0, vx: 0, vz: 0,
    hp: GAME.hp, alive: false, k: 0, d: 0, lastShot: 0, lastStateAt: 0, hist: [], protUntil: 0, tpUntil: 0, respawnAt: 0, rtt: 100, viol: 0, tokens: TUNE.msgBurst, tokAt: Date.now(), beat: true, pingAt: 0 };
  ws.p = p;
  const jt = setTimeout(() => { if (!p.joined) ws.close(1008, 'join timeout'); }, TUNE.joinTimeoutMs);
  ws.on('pong', () => { p.beat = true; p.rtt = p.rtt * .7 + clamp(Date.now() - p.pingAt, 1, 2000) * .3; });
  ws.on('message', (raw, isBinary) => {
    if (isBinary) return;
    const now = Date.now(); p.tokens = Math.min(TUNE.msgBurst, p.tokens + (now - p.tokAt) / 1000 * TUNE.msgPerSec); p.tokAt = now;
    if (--p.tokens < -200) { ws.close(1008, 'rate'); return; } if (p.tokens < 0) return;
    let m; try { m = JSON.parse(raw.toString()); } catch (e) { return; }
    if (!m || typeof m !== 'object') return;
    if (m.t === 'join') onJoin(p, m);
    else if (!p.joined) return;
    else if (m.t === 'state') onState(p, m);
    else if (m.t === 'shoot') onShoot(p, m);
    else if (m.t === 'npc') onNpc(p, m);
    else if (m.t === 'nhit') { const h = hostOf(p.room), d = num(m.d); if (h && h !== p && p.alive && d !== null) send(h.ws, { t: 'nhit', id: p.id, i: m.i | 0, d: clamp(d, 0, 150) }); }
  });
  ws.on('close', () => {
    clearTimeout(jt); ipCount.set(ip, Math.max(0, (ipCount.get(ip) || 1) - 1));
    if (p.room) { p.room.players.delete(p.id); bcast(p.room, { t: 'leave', id: p.id }); if (!p.room.players.size) rooms.delete(p.room.name); }
  });
  ws.on('error', () => {});
});

const tickTimer = setInterval(tick, 1000 / TUNE.tickHz);
const hbTimer = setInterval(() => {
  for (const ws of wss.clients) { if (!ws.p.beat) { ws.terminate(); continue; } ws.p.beat = false; ws.p.pingAt = Date.now(); try { ws.ping(); } catch (e) {} }
}, 5000);

function shutdown() {
  clearInterval(tickTimer); clearInterval(hbTimer);
  for (const ws of wss.clients) ws.close(1001, 'server restart');
  server.close(() => process.exit(0)); setTimeout(() => process.exit(0), 2000).unref();
}
process.on('SIGTERM', shutdown); process.on('SIGINT', shutdown);
process.on('uncaughtException', e => console.error('uncaught', e));
process.on('unhandledRejection', e => console.error('unhandled', e));

server.listen(PORT, '0.0.0.0', () => console.log('cg-server listening on ' + PORT));
