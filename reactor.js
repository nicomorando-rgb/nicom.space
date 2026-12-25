// An open-pool research reactor, seen from the edge of the pool. The core stands at the bottom of the water in its
// own blue light. Three of the elements are the links, and a robot arm pulls them out for you: it goes where your cursor goes.
// The blue is Cherenkov light. Only fuel under water makes it, so it goes where the fuel goes, and goes out in air.
(() => {
  'use strict';
  const root = document.documentElement, $ = s => document.querySelector(s);
  const reduce = matchMedia('(prefers-reduced-motion: reduce)').matches;
  const clamp = (v, a, b) => Math.max(a, Math.min(b, v)), lerp = (a, b, t) => a + (b - a) * t, rand = (a, b) => a + Math.random() * (b - a);
  const smooth = t => { t = clamp(t, 0, 1); return t * t * (3 - 2 * t); };
  const ease = t => { t = clamp(t, 0, 1); return t * t * t * (10 + t * (6 * t - 15)); };      // starts and stops without a jerk, as a servo does
  const TAU = Math.PI * 2, plain = e => !(e.button || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey);

  // ---------- vectors ----------
  const V = (x, y, z) => [x, y, z], add = (a, b, k = 1) => [a[0] + b[0] * k, a[1] + b[1] * k, a[2] + b[2] * k], sub = (a, b) => add(a, b, -1);
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2], cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const len = a => Math.hypot(...a), norm = a => { const l = len(a) || 1; return [a[0] / l, a[1] / l, a[2] / l]; }, mix = (a, b, t) => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];
  // a rigid placement: origin, and where up points; `side` keeps it from spinning
  const place = (o, up, side = V(1, 0, 0), sy = 1, sr = 1) => { const y = norm(up), z = norm(cross(side, y)), x = cross(y, z); return new Float32Array([x[0] * sr, x[1] * sr, x[2] * sr, 0, y[0] * sy, y[1] * sy, y[2] * sy, 0, z[0] * sr, z[1] * sr, z[2] * sr, 0, o[0], o[1], o[2], 1]); };

  // ---------- the reactor, in metres-ish: the water's surface is y = 0 ----------
  const POOL = 2.5, DECK = .13, TOP = -1.42, FLOOR = -3.3, PITCH = .19, LEN = 1.95, KNOB = -1.04;   // TOP: top of the ordinary elements; KNOB: where the gripper takes hold of ours
  const ELEMENTS = [[0, 0]]; for (let k = 1; k <= 5; k++) for (let i = 0; i < 6 * k; i++) { const a = i / (6 * k) * Math.PI * 2; ELEMENTS.push([Math.cos(a) * k * PITCH, Math.sin(a) * k * PITCH]); }
  const slotOf = (x, z) => ELEMENTS.reduce((b, e, i) => Math.hypot(e[0] - x, e[1] - z) < Math.hypot(ELEMENTS[b][0] - x, ELEMENTS[b][1] - z) ? i : b, 0);
  const CONTROL = [3, 9, 15, 21].map(i => ELEMENTS.splice(37 + i - (i - 3) / 6, 1)[0]);      // four of the places are for control rods

  // ---------- the water's surface ----------
  // A round pool can only move in certain shapes: Bessel functions across, whole waves round. Each swings by itself, at the very rate its wavelength gives it on deep water
  // (gravity for the long ones, surface tension for the short), and the sum of them all is the true motion. So long waves outrun short ones, a drop leaves a train of rings,
  // rings bounce off the wall and meet again on the far side, and whatever moves drags a V behind it.
  const SEA = (() => {
    const small = reduce || matchMedia('(pointer: coarse)').matches, KM = small ? 104 : 150, NR = small ? 80 : 104, NT = small ? 256 : 512, DX = .04, NX = Math.ceil(KM / DX) + 3, MM = KM + 2, tab = new Float64Array((MM + 1) * NX), col = new Float64Array(MM + 80);
    for (let i = 1; i < NX; i++) {                             // every Bessel function at once, by running their recurrence downwards
      const x = i * DX, top = Math.min(MM + 30, Math.ceil(x + 9 * Math.cbrt(x) + 14)), d = 2 / x; let a = 0, b = 1e-250, sum = 0;
      for (let m = top; m >= 0; m--) { col[m] = b; if (!(m & 1)) sum += m ? 2 * b : b; const c = m * d * b - a; a = b; b = c; if (b > 1e200 || b < -1e200) { a *= 1e-200; b *= 1e-200; sum *= 1e-200; for (let q = m; q <= top; q++) col[q] *= 1e-200; } }
      for (let m = Math.min(MM, top); m >= 0; m--) tab[m * NX + i] = col[m] / sum;
    } tab[0] = 1;
    const J = (m, x) => { const f = x / DX, i = Math.min(NX - 2, f | 0), u = f - i; return tab[m * NX + i] * (1 - u) + tab[m * NX + i + 1] * u; }, dJ = (m, i) => m ? (tab[(m - 1) * NX + i] - tab[(m + 1) * NX + i]) / 2 : -tab[NX + i];
    const M = [], K = [], first = [0]; let mTop = 0;           // the ones that fit: flat where they meet the wall
    for (let m = 0; m <= KM; m++) { for (let i = Math.max(12, m * .9 / DX | 0); i < NX - 1; i++) { const p = dJ(m, i), q = dJ(m, i + 1); if (p > 0 === q > 0) continue; const x = (i + p / (p - q)) * DX; if (x <= KM) { M.push(m); K.push(x / POOL); } } first.push(M.length); if (first[m + 1] > first[m]) mTop = m; }
    const n = M.length, f32 = k => new Float32Array(k), R = f32(n * NR), size = f32(n), rate = f32(n), die = f32(n), stirs = f32(n), a0 = f32(n), a1 = f32(n), b0 = f32(n), b1 = f32(n), from = new Int32Array(n), dr = POOL / (NR - .5); let band = 0, busy = 0;
    for (let q = 0; q < n; q++) if (K[q] > 2.5 && K[q] < 19) band++;
    for (let q = 0; q < n; q++) {
      const m = M[q], k = K[q], e = J(m, k * POOL); size[q] = 1 / (POOL * POOL / 2 * (1 - (m / (k * POOL)) ** 2) * e * e * (m ? Math.PI : TAU)); rate[q] = Math.sqrt(9.5 * k + .0007 * k ** 3); die[q] = .16 + .0012 * k * k;
      if (k > 2.5 && k < 19) stirs[q] = Math.sqrt(size[q] * Math.PI * POOL * POOL * 2 * die[q] / band) / k; for (let i = 0; i < NR; i++) { const v = J(m, Math.min(k * POOL, k * (i + .5) * dr)); R[q * NR + i] = v; if (Math.abs(v) < 2e-4 && from[q] === i) from[q] = i + 1; }
    }
    const hgt = f32(NR * NT), surf = f32(NR * NT * 4), re = f32(NT), im = f32(NT), C = f32((mTop + 1) * NR), S = f32((mTop + 1) * NR), cw = f32(NT), sw = f32(NT), cm = f32(mTop + 1), sm = f32(mTop + 1), rev = new Uint16Array(NT), soft = {};
    for (let i = 0; i < NT; i++) { let r = 0; for (let b = 1, c = NT >> 1; c; b <<= 1, c >>= 1) if (i & b) r |= c; rev[i] = r; cw[i] = Math.cos(TAU * i / NT); sw[i] = Math.sin(TAU * i / NT); }
    function push(x, z, r, a) {                                // raise (or lower) a soft round patch of water
      const far = Math.hypot(x, z); if (!(far < POOL + r)) return; const g = soft[r] || (soft[r] = Float32Array.from(K, (k, q) => Math.PI * r * r * Math.exp(-k * k * r * r / 4) * size[q])), f = clamp(Math.min(POOL, far) / dr - .5, 0, NR - 1.001), i = f | 0, u = f - i, c = far ? x / far : 1, e = far ? z / far : 0; cm[0] = 1; for (let m = 1; m <= mTop; m++) { cm[m] = cm[m - 1] * c - sm[m - 1] * e; sm[m] = sm[m - 1] * c + cm[m - 1] * e; }
      for (let q = 0, o = i; q < n; q++, o += NR) { const v = a * g[q] * (R[o] * (1 - u) + R[o + 1] * u), m = M[q]; a0[q] += v * cm[m]; a1[q] += v * sm[m]; }
    }
    function step(dt, wind) {                                  // wind: how much the pumps and the warm water keep it moving
      const s = wind * Math.sqrt(dt * 3); for (let q = 0; q < n; q++) { const c = Math.cos(rate[q] * dt), z = Math.sin(rate[q] * dt), e = Math.exp(-die[q] * dt), A = a0[q], B = b0[q], P = a1[q], Q = b1[q], w = stirs[q] * s; a0[q] = (A * c + B * z) * e; b0[q] = (B * c - A * z) * e; a1[q] = (P * c + Q * z) * e; b1[q] = (Q * c - P * z) * e; if (w) { a0[q] += w * (Math.random() * 2 - 1); a1[q] += w * (Math.random() * 2 - 1); } }
      C.fill(0); S.fill(0); for (let m = 0; m <= mTop; m++) { const o = m * NR; for (let q = first[m]; q < first[m + 1]; q++) { const a = a0[q], b = a1[q], p = q * NR; for (let i = from[q]; i < NR; i++) { const v = R[p + i]; C[o + i] += a * v; S[o + i] += b * v; } } }
      for (let i = 0; i < NR; i += 2) {                        // round each ring, two rings at a time: a fast Fourier transform
        re.fill(0); im.fill(0); re[0] = C[i]; im[0] = C[i + 1]; for (let m = 1; m <= mTop; m++) { const o = m * NR + i, a = C[o] / 2, b = -S[o] / 2, c = C[o + 1] / 2, d = -S[o + 1] / 2, p = rev[m], q = rev[NT - m]; re[p] = a - d; im[p] = b + c; re[q] = a + d; im[q] = c - b; }
        for (let half = 1, hop = NT >> 1; hop; half *= 2, hop >>= 1) for (let k = 0; k < half; k++) { const c = cw[k * hop], z = sw[k * hop]; for (let j = k; j < NT; j += half * 2) { const l = j + half, x = re[l] * c - im[l] * z, y = re[l] * z + im[l] * c; re[l] = re[j] - x; im[l] = im[j] - y; re[j] += x; im[j] += y; } }
        hgt.set(re, i * NT); hgt.set(im, (i + 1) * NT);
      }
      for (let i = 0; i < NR; i++) {                           // and its slope, everywhere
        const o = i * NT, up = Math.min(NR - 1, i + 1) * NT, dn = (i ? i - 1 : 0) * NT, turn = i ? 0 : NT >> 1, kr = 1 / (2 * dr), kt = NT / (2 * TAU * (i + .5) * dr);
        for (let j = 0; j < NT; j++) { const hr = (hgt[up + j] - hgt[dn + (j + turn) % NT]) * kr, ht = (hgt[o + (j + 1) % NT] - hgt[o + (j || NT) - 1]) * kt, k = (o + j) * 4; surf[k] = hr * cw[j] - ht * sw[j]; surf[k + 1] = hr * sw[j] + ht * cw[j]; surf[k + 2] = hgt[o + j]; }
      }
    }
    const depth = (x, z) => { const r = Math.min(POOL, Math.hypot(x, z)); return hgt[Math.min(NR - 1, r / dr | 0) * NT + (Math.round(Math.atan2(z, x) / TAU * NT) + NT) % NT]; };
    return { push, step, depth, surf, NR, NT, small, span: dr * NR };
  })(), push = SEA.push, depth = SEA.depth;

  // ---------- gl ----------
  const canvas = $('#view'), gl = canvas.getContext('webgl2', { antialias: true, alpha: true, premultipliedAlpha: true, powerPreference: 'high-performance' });
  if (!gl) return;                                             // no 3D: the page is still a name and three links
  canvas.addEventListener('webglcontextlost', e => e.preventDefault()); canvas.addEventListener('webglcontextrestored', () => location.reload());
  const NEAR = .8, FAR = 40, SPAN = 2 * (POOL + .06), f3 = v => v.toFixed(4);
  const COMMON = `#version 300 es
  precision highp float; precision highp sampler2D;
  uniform vec3 uEye, uUp, uBack; uniform vec4 uCam; uniform float uT, uPower; uniform vec4 uRod[8]; uniform sampler2D uWave, uName, uFlux;     // uCam: cx, cy, focal, pixel ratio; uRod: our three, top xyz + strength, bottom xyz
  uniform float uRoom, uMark; uniform vec4 uSpot, uHot; uniform vec3 uAim;      // uRoom: the lights in the hall, 0 to 1; uSpot, uAim: the lamp in the gripper; uHot: the demon core, and how close it is to going off; uMark: whose name is on this rod
  const float TOP = ${f3(TOP)}, POOL = ${f3(POOL)}, DECK = ${f3(DECK)};
  const vec3 KEY = normalize(vec3(-.42, .86, .38)), DECKC = vec3(.79, .40, .035), BLUE = vec3(.13, .74, 1.90), WARM = vec3(1., .92, .74); const vec2 CAST = vec2(.46, .26);     // which way shadows fall, per unit of height
  vec4 wave(vec2 q) { return textureLod(uWave, vec2(atan(q.y, q.x) / 6.2831853 + ${f3(.5 / SEA.NT)}, length(q) / ${f3(SEA.span)}), 0.); }      // slope, and height
  float flux(vec2 q) { return texture(uFlux, q / 2.6 + .5).r; }      // how hard the core is running, just here
  vec2 tame(vec2 g) { return g / sqrt(1. + dot(g, g) * 7.); }
  const vec2 BEND = vec2(.044, .030);                          // how far a slope shifts what's under it, per focal length
  float grain(vec2 p) { return fract(52.9829189 * fract(dot(p, vec2(.06711056, .00583715)))); }
  vec3 tone(vec3 c) { return pow(1. - exp(-c * 1.25), vec3(1. / 2.2)); }
  vec3 untone(vec3 c) { return -log(1. - min(pow(c, vec3(2.2)), vec3(.997))) / 1.25; }
  vec3 look(vec2 px) { vec2 s = (px / uCam.w - uCam.xy) / uCam.z; return vec3(1., 0., 0.) * s.x + uUp * s.y - uBack; }
  float spot(vec3 p) { vec3 d = p - uSpot.xyz; float h = dot(d, uAim), r = length(d - uAim * h) / (.07 + .21 * max(h, 0.)); return h < 0. ? 0. : uSpot.w * smoothstep(1.35, .45, r) / (1. + h * h * .22); }
  vec3 hot(vec3 p, vec3 n) { vec3 d = uHot.xyz - p; float q = dot(d, d); return vec3(.10, .55, 1.80) * uHot.w * (.03 + .97 * max(dot(n, d) / sqrt(q + 1e-5), 0.)) / (.10 + q * 2.2); }      // its light
  float mark(vec3 l) {                                         // a name, read down the rod
    if (uMark < .5) return 0.; vec2 t; if (uMark > 4.5) t = vec2(l.x / .31 + .60, .5 + (l.z - .160) / .085) + step(l.y, .12) * 9.; else if (uMark > 3.5) t = vec2((sign(l.x) * (l.y - 1.13)) / .54 + .5, .5 - l.z / .135); else t = vec2((l.y + .592) / .33, .5 + atan(l.x, l.z) / 1.75); return t.x < 0. || t.x > 1. || t.y < 0. || t.y > 1. || (uMark < 3.5 && l.z < 0.) ? 0. : texture(uName, vec2(t.x, (uMark - 1. + t.y) / 8.)).r;
  }
  float seg(vec3 p, vec3 a, vec3 b) { vec3 d = b - a; float t = clamp(dot(p - a, d) / max(dot(d, d), 1e-5), 0., 1.); return length(p - a - d * t); }`;
  const SHADOW = `
  uniform vec4 uCap[32]; uniform int uCaps; uniform float uSelf;
  float shadow(vec3 p) {                                       // soft-edged shadows of rods and tubes, softer the higher they are
    float sh = 0.; for (int i = 0; i < uCaps; i++) {
      vec3 A = uCap[i * 2].xyz, B = uCap[i * 2 + 1].xyz; float ra = uCap[i * 2].w; vec2 a2 = A.xz + CAST * (A.y - p.y), b2 = B.xz + CAST * (B.y - p.y), e = b2 - a2;
      float k = clamp(dot(p.xz - a2, e) / max(dot(e, e), 1e-5), 0., 1.), q = length(p.xz - a2 - e * k), up = mix(A.y, B.y, k), soft = .02 + max(up, 0.) * .055; sh = max(sh, smoothstep(ra + soft, ra - soft, q) * min(1., ra * 2.2 / soft) * mix(1., smoothstep(ra * 1.05, ra * 1.7, up - p.y), uSelf));      // uSelf: this is one of the things that cast them, so it mustn't shade itself
    } return sh;
  }`;
  const HALL = `
  // the hall, as shiny things see it: yellow floor, the pool, a pale ceiling with long lamps
  vec3 hall(vec3 d, vec3 p, float rough) {
    float over = 1. - smoothstep(POOL * .35, POOL * 1.7, length(p.xz + d.xz * max(p.y, .4) / max(-d.y, .25)));
    vec3 low = mix(DECKC * .62 * uRoom, vec3(.02, .05, .10) + vec3(.05, .16, .32) * uPower * .42, over), c = mix(low, vec3(.30, .31, .33) * uRoom, smoothstep(-.22 - rough * .3, .22 + rough * .3, d.y));
    float w = .05 + rough * .35; if (uRoom < .01) return c;
    c += uRoom * 2.6 / (1. + rough * 5.) * smoothstep(1. - .10 - w, 1. - .05, dot(d, KEY));
    c += uRoom * 1.4 / (1. + rough * 6.) * smoothstep(.20 + w, .10, abs(d.x - .55)) * smoothstep(.15, .5, d.y);
    c += uRoom * .9 / (1. + rough * 7.) * smoothstep(.10 + w, .03, abs(d.x + .72)) * smoothstep(.0, .4, d.y);
    return c;
  }`;
  const VS = COMMON + `
  layout(location=0) in vec3 aP; layout(location=1) in vec3 aN; layout(location=2) in vec4 aC; layout(location=3) in vec2 aM; layout(location=4) in vec3 aO; layout(location=5) in vec4 aV;
  uniform mat4 uVP, uM; uniform vec2 uView; uniform float uBend; out vec3 P, N, L; out vec4 C; out vec2 M;
  void main() {
    vec4 p = uM * vec4(aP, 1.); mat3 m = mat3(uM); N = m * (aN / vec3(dot(m[0], m[0]), dot(m[1], m[1]), dot(m[2], m[2])));
    if (aV.w > 0.) { float l = length(aV.xyz); vec3 u = aV.xyz / max(l, 1e-4), b = aP * aV.w; p.xyz = b + u * dot(b, u) * min(l * .20, 1.7); }      // a flying drop, drawn out along its path
    p.xyz += aO; P = p.xyz; L = aP; C = aC; M = aM; gl_Position = uVP * p;
    if (uBend > 0. && P.y < 0.) { vec3 a = uEye + (P - uEye) * uEye.y / (uEye.y - P.y); gl_Position.xy -= tame(wave(a.xz).xy) * BEND * uView * clamp(-P.y * 1.1, 0., 1.) * gl_Position.w; }   // seen through the ripples
  }`;
  // what's under water. In the bed (everything that never moves) lamplight and core light are kept apart, so the core can brighten later
  const UNDER = COMMON + `
  in vec3 P, N, L; in vec4 C; in vec2 M; uniform float uSteps, uWall, uGas; uniform sampler2D uDeep;     // C: colour + metal; M: rough, own light
  #ifdef BED
  layout(location=0) out vec4 o; layout(location=1) out vec4 o2;
  #else
  out vec4 o;
  #endif
  float shine(vec3 p) {                                        // how much light the water itself gives off at p
    float r = length(p.xz), h = p.y - TOP, in_ = 1. - smoothstep(.80, 1.16, r);
    float d = in_ * (h < 0. ? smoothstep(-1.75, -1.0, h) * (1. - .72 * smoothstep(-.55, 0., h)) : .28 * exp(-h * 9.)) * (5.4 - 3.5 * r);
    return d + .050 * exp(-1.75 * length(vec2(max(r - .95, 0.), max(h, 0.) * 1.05)));
  }
  void main() {
    if (P.y > .004) discard;
    vec3 n = normalize(N), v = normalize(uEye - P), base = C.rgb; if (dot(n, v) < 0.) { if (uWall > .5) discard; n = -n; }
    #ifndef BED
    base *= 1. - .82 * mark(L);
    if (gl_FragCoord.z > texelFetch(uDeep, ivec2(gl_FragCoord.xy), 0).r + .0004) discard;
    #endif
    if (uWall > .5) {                                          // the tank: welded aluminium panels
      float a = atan(P.z, P.x), s = abs(fract(a * 10. / 6.2831853 + .5) - .5) * 6.2831853 / 10. * POOL, y = abs(fract((P.y + .15) / 1.05 + .5) - .5) * 1.05, e = min(s, y);
      base *= 1. - .35 * smoothstep(.022, .006, e) + .12 * smoothstep(.05, .02, e);
    }
    // lamplight comes in through the surface, so the near side of the tank is in the shade of its own edge
    vec2 in_ = P.xz + KEY.xz / KEY.y * -P.y; float lit = smoothstep(POOL + .10, POOL - .22 , length(in_)), spec = pow(max(dot(reflect(-v, n), KEY), 0.), 26.);
    vec3 lamp = exp(P.y * vec3(1.9, .85, .60)) * (.085 + (.52 * max(dot(n, KEY), 0.) + .7 * spec * C.a + .22 * pow(spec, 1.6) * (1. - uWall)) * lit) * vec3(.80, .95, 1.) * uRoom, in2 = vec3(1. - .90 * smoothstep(TOP - .02, TOP - .22, P.y) * smoothstep(1.13, 1.06, length(P.xz))); lamp *= in2;      // and hardly any gets down between the elements
    vec3 q = vec3(P.xz * min(1., .75 / max(length(P.xz), 1e-3)), 0.).xzy; q.y = clamp(P.y, TOP - 1.2, TOP - .05); vec3 to = q - P; float dd = dot(to, to);
    vec3 glow = vec3(.05, .42, 1.15) * .50 / (.75 + dd * 1.35) * max(0., (dot(n, normalize(to + 1e-4)) + .45) / 1.45), own = vec3(0.);
    #ifndef BED
    own += hot(P, n); own += WARM * spot(P) * (.25 + .75 * max(dot(n, -uAim), 0.)) * 1.5;
    for (int i = 0; i < 4; i++) if (uRod[i * 2].w > 0.) { float w = seg(P, uRod[i * 2].xyz, uRod[i * 2 + 1].xyz); own += vec3(.06, .34, 1.15) * uRod[i * 2].w * .10 / (.03 + w * w * 2.2); }
    #endif
    vec3 ray = P - uEye; float t0 = uEye.y / (uEye.y - P.y); vec3 a = uEye + ray * t0, dir = normalize(ray); float far = length(P - a), j = grain(gl_FragCoord.xy); vec3 scat = vec3(0.);
    for (float i = 0.; i < uSteps; i++) { float u = 1. - (i + j) / uSteps, s = far * (1. - u * u); scat += shine(a + dir * s) * exp(-s * vec3(.55, .16, .06)) * far * u * 2. / uSteps; }   // most steps near the bottom, where the light is
    vec3 fog = exp(-far * vec3(.62, .20, .09)), mine = base * M.y * 2.6 * (.45 + .55 * uRoom) * (.22 + .78 * pow(max(dot(n, normalize(vec3(-.25, .75, .6))), 0.), 1.3)) + M.y * pow(max(dot(reflect(-v, n), KEY), 0.), 40.) * .5 * uRoom; mine *= in2;
    vec3 one = (base * (lamp + own) + mine) * fog + vec3(.0004, .0040, .0105) * (1. - exp(-far * .8)) * uRoom, two = base * glow * fog + scat * BLUE;
    #ifdef BED
    o = vec4(tone(one) + (j - .5) / 255., clamp(-P.y * 1.1, 0., 1.)); o2 = vec4(tone(two) + (j - .5) / 255., 1.);      // alpha keeps the depth: deep things bend more
    #else
    if (uGas > .5) {                                           // a bubble: only its edge catches the light
      float e = pow(1. - max(dot(n, v), 0.), 2.2), up = pow(max(dot(n, normalize(vec3(-.3, .8, .5))), 0.), 18.); vec3 c = (vec3(.22, .40, .55) + two * 3. + own * 1.5) * e + up * vec3(.9, 1., 1.1) * 1.4; float a = clamp(e * .9 + up, 0., 1.);
      o = vec4(tone(c) * a, a); return;
    }
    o = vec4(tone(one + two * mix(uPower, flux(P.xz), smoothstep(1.3, 1., length(P.xz)))), 1.);
    #endif
  }`;
  const AIR = COMMON + HALL + SHADOW + `
  in vec3 P, N, L; in vec4 C; in vec2 M; uniform float uClip, uFilm, uShade, uDrop, uCone; uniform vec4 uFade; uniform float uSeam; uniform sampler2D uWeb; out vec4 o;      // uSeam: which part of the robot this is, for the hairline joints between its covers
  float seam() {
    if (uSeam < .5) return 0.; float d, on = 1.; if (uSeam < 1.5) { d = abs(length(L.xy) - .150); on = step(.06, abs(L.z)); } else if (uSeam < 2.5) { d = abs(length(L.xy) - .112); on = step(.06, abs(L.z)) * step(L.x, .13); } else if (uSeam < 3.5) d = min(abs(L.y - 1.52), abs(L.y - .70)); else d = abs(L.y - .100);
    float w = min(fwidth(d) * .7, .01); return .62 * on * smoothstep(.0030 + w, .0030 - w * .3, d);
  }
  void main() {
    if (uClip > .5 && P.y < 0.) discard;
    vec3 n = normalize(N), v = normalize(uEye - P), base = C.rgb; float metal = C.a, rough = M.x; if (dot(n, v) < 0.) n = -n;
    float fres = pow(1. - max(dot(n, v), 0.), 5.);
    if (uCone > 0.) { float f = abs(dot(n, v)), k = clamp(1. + L.y / 1.9, 0., 1.); k *= k * f * f * uCone; o = vec4(WARM * k, k); return; }      // the lamp's beam, as far as you can see it in air
    { float w = mark(L); base = uMark > 3.5 && uMark < 4.5 ? mix(base, vec3(.60, .018, .022), w) : base * (1. - .85 * w); }
    base *= 1. - seam();
    if (uDrop > .5) {                                          // water in the air
      vec3 c = (hall(refract(-v, n, .75), P, .1) + vec3(.06, .10, .14)) * vec3(.75, .92, 1.05) + hall(reflect(-v, n), P, 0.) * (.06 + .9 * fres) + pow(max(dot(reflect(-v, n), KEY), 0.), 36.) * 4. * uRoom + vec3(.35, .45, .5) * uRoom * pow(max(dot(n, normalize(vec3(.3, .5, .8))), 0.), 8.); o = vec4(tone(c), 1.); return;
    }
    float k = dot(n, KEY), over = 1. - smoothstep(POOL * .8, POOL * 1.3, length(P.xz)); vec3 low = mix(DECKC * .55 * uRoom, vec3(.02, .10, .25) * (.5 + .5 * uPower), over);
    float sh = uShade > .5 ? 1. - .55 * shadow(P) : 1.;
    vec3 amb = mix(low, vec3(.50, .52, .55) * uRoom + .004, n.y * .5 + .5), c = base * (1. - metal) * (amb * mix(1., sh, .6) + 1.15 * uRoom * vec3(1., .96, .88) * max(0., (k + .22) / 1.22) * sh);
    c += base * vec3(.10, .55, 1.35) * uPower * mix(1., min(textureLod(uWeb, P.xz / ${f3(SPAN)} + .5, 0.).r * 4., 3.), .75) * over * exp(-max(P.y, 0.) * 1.1) * max(0., .35 - n.y * .75) * (1. - metal * .4) + base * WARM * spot(P) * (.15 + .85 * max(dot(n, -uAim), 0.)) * .8;      // blue from below, and the gripper's own lamp
    c += (base + .03) * hot(P, n) * .8;
    c += hall(reflect(-v, n), P, rough) * mix(vec3(.045 + .5 * fres * (1. - rough)), base, metal) * sh; c += base * M.y * .35 + vec3(1., .97, .92) * pow(max(dot(reflect(-v, n), KEY), 0.), 70.) * max(0., .75 - rough * 2.) * (1. - metal) * uRoom * sh;      // a lacquered shine on smooth things
   
    if (uFilm > 0.) c = mix(c, c * .86, uFilm) + hall(reflect(-v, normalize(n + .06 * sin(P.yzx * vec3(31., 47., 39.)))), P, .02) * (.05 + .95 * fres) * uFilm;      // a wet coat
    o = vec4(tone(c * (1. - .95 * uFade.w * smoothstep(.45, 2.3, length(P - uFade.xyz)))), 1.);      // held up to you, only the rod is in the light
  }`;
  const FULL = `#version 300 es
  void main() { gl_Position = vec4(vec2((gl_VertexID << 1) & 2, gl_VertexID & 2) * 2. - 1., 0., 1.); }`;
  const WVS = `#version 300 es
  layout(location=0) in vec3 aP; uniform mat4 uVP; out vec3 P; void main() { P = aP; gl_Position = uVP * vec4(aP, 1.); }`;
  // the water: the bed and whatever moves over it, bent by the waves, with the light that comes through them
  const WATER = COMMON + `
  in vec3 P; uniform sampler2D uBed, uGlow, uDeep, uLive, uWeb; uniform vec4 uBox; out vec4 o;       // uBox: the part of the screen those were drawn for
  vec2 haze(vec2 q) { q.y += uT * .16; float a = sin(q.x * 19. + sin(q.y * 13. + uT * 1.7) * 1.6), b = sin(q.y * 17. - uT * 1.1 + sin(q.x * 11. - uT * .9) * 1.8); return vec2(a * b, b * sin(q.x * 27. - q.y * 9. + uT * 2.3)); }
  void main() {
    vec2 q = P.xz, at = (gl_FragCoord.xy - uBox.xy) / uBox.zw; vec4 w = wave(q) * smoothstep(POOL + .01, POOL - .16, length(q)); vec2 g = tame(w.xy), off = g * BEND * uCam.z * uCam.w; vec3 d0 = look(gl_FragCoord.xy); vec2 hq = (uEye + d0 * (uEye.y - TOP + .15) / -d0.y).xz;
    off += haze(hq) * smoothstep(1.35, .5, length(hq)) * min(uPower, 3.) * uCam.z * uCam.w * .0006;      // warm water rising off the core, the way air shakes over a road
    off *= .05 + .95 * texture(uBed, at).a; off *= smoothstep(.15, .7, texture(uBed, at + off / uBox.zw).a); vec2 uv = at + off / uBox.zw;
    vec3 dir = look(gl_FragCoord.xy + off), p = uEye + dir * ${f3(2 * NEAR * FAR)} / (${f3(FAR + NEAR)} - (texture(uDeep, uv).r * 2. - 1.) * ${f3(FAR - NEAR)});
    vec2 in_ = p.xz + KEY.xz / KEY.y * -p.y; float deep = clamp(-p.y, 0., 2.), bright = mix(1., min(textureLod(uWeb, in_ / ${f3(SPAN)} + .5, 0.).r * 4., 3.4), min(deep * 1.1, 1.) * .92);
    vec2 cq = (uEye + dir * (uEye.y - TOP + .10) / -dir.y).xz, cq2 = (uEye + dir * (uEye.y - TOP + .42) / -dir.y).xz; float shed = mix(uPower, flux(cq) * .6 + flux(cq2) * .4, smoothstep(1.45, 1.0, length(cq)));      // each element gives its own light
    vec3 c = untone(texture(uBed, uv).rgb) * (max(bright, .25) * uRoom + spot(p) * 5.5 * WARM * exp(-deep * vec3(.40, .10, .06))) + untone(texture(uGlow, uv).rgb) * shed, u = normalize(dir); float far = length(p - uEye);
    for (int i = 0; i < 4; i++) if (uRod[i * 2].w > 0.) {      // the light round a lifted rod, and the old fuel in its rack: closest approach of the line of sight
      vec3 A = uRod[i * 2].xyz, e = uRod[i * 2 + 1].xyz - A, r = uEye - A; float a = dot(e, e), b = dot(u, e), cc = dot(u, r), den = max(a - b * b, 1e-4), k = clamp((dot(e, r) - b * cc) / den, 0., 1.), s = b * k - cc, m = length(r + u * s - e * k), d = seg(p, A, A + e);
      float air = .27 / clamp(sqrt(den / max(a, 1e-4)), .45, 1.); c += BLUE * uRod[i * 2].w * (1.9 * exp(-m * m * 42.) * air + .15 * exp(-m * 3.2)) * smoothstep(-.30, .12, far - s) + vec3(.06, .34, 1.15) * uRod[i * 2].w * .024 / (.03 + d * d * 2.2);
    }
    { float cc = dot(uHot.xyz - uEye, u), m = length(uEye + u * cc - uHot.xyz); c += uHot.w * (BLUE * (.30 * exp(-m * m * 7.) + .07 * exp(-m * 1.7)) + untone(texture(uBed, uv).rgb) * vec3(.10, .5, 1.6) * .9 / (.5 + dot(p - uHot.xyz, p - uHot.xyz))); }
    if (uSpot.w > 0.) {                                        // the gripper's lamp, as a shaft through the water
      float drop = max(uSpot.y, 0.) / max(-uAim.y, .3); vec3 A = uSpot.xyz + uAim * drop, e = uAim * 2.6, r = uEye - A; float a = dot(e, e), b = dot(u, e), cc = dot(u, r), den = max(a - b * b, 1e-4), k = clamp((dot(e, r) - b * cc) / den, 0., 1.), s = b * k - cc, m = length(r + u * s - e * k), w = .07 + .19 * (drop + k * 2.6);
      c += vec3(.45, .95, .85) * uSpot.w * .11 * exp(-m * m / (w * w) * 1.6) * exp(-k * 2.4) * smoothstep(-.2, .15, far - s);
    }
    vec3 s = tone(c); vec4 live = texture(uLive, at); s = s * (1. - live.a) + live.rgb; c = pow(s, vec3(2.2));
    // on top: the hall reflected. The lamps lie just outside what still water shows, so only ripples catch them
    vec3 n = normalize(vec3(-g.x, 1., -g.y)), v = normalize(uEye - P), r = reflect(-v, n); float f = .02 + .98 * pow(1. - max(dot(n, v), 0.), 5.), up = -r.z / max(r.y, .05);
    vec3 sky = vec3(.05, .09, .12) + vec3(.55, .62, .66) * smoothstep(1.02, 1.26, up) + 8. * vec3(.92, .97, 1.) * (smoothstep(1.28, 1.60, up) * smoothstep(2.1, 1.6, up) + smoothstep(.54, .32, up) * smoothstep(.02, .30, up));
    c += f * sky * uRoom;
    float rim = length(q); c += (1. - smoothstep(POOL, POOL - .04, rim)) * vec3(.05, .07, .08) * uRoom;
    o = vec4(pow(c, vec3(1. / 2.2)) + (grain(gl_FragCoord.xy) - .5) / 255., 1.);
  }`;
  // The light on the bottom of a pool: the surface is a sheet of weak lenses. A fine net is laid on it and every knot is moved to where its ray of lamplight lands; where the net bunches up, it's bright.
  const NET = 220, CVS = COMMON + `
  out vec2 q;
  void main() { q = (vec2(gl_VertexID % ${NET}, gl_VertexID / ${NET}) / ${NET - 1}. * 2. - 1.) * ${f3(SPAN / 2)}; vec2 to = q + tame(wave(q).xy) * smoothstep(${f3(POOL)}, ${f3(POOL - .15)}, length(q)) * uThrow; gl_Position = vec4(to / ${f3(SPAN / 2)}, 0., 1.); }`.replace('out vec2 q;', 'out vec2 q; uniform float uThrow;'), CFS = `#version 300 es
  precision highp float; in vec2 q; out vec4 o; void main() { vec2 a = dFdx(q), b = dFdy(q); o = vec4(vec3(abs(a.x * b.y - a.y * b.x) * ${f3((512 / SPAN) ** 2 / 4)}), 1.); }`;
  // the floor is the page itself; this lays shadows on it, and the dark when the lights are out, and the light of the pool
  const FLOORS = COMMON + SHADOW + `
  uniform float uFlat, uFlash; uniform vec3 uInk, uFoot; out vec4 o;
  void main() {
    if (uFlat > 0.) { o = vec4(uInk * uFlat, uFlat); return; }
    vec3 d = look(gl_FragCoord.xy), p = uEye + d * (uEye.y - DECK) / -d.y; float r = length(p.xz); if (r < POOL + .05) discard;
    float a = max(.24 * exp(-(r - POOL - .09) * 15.), shadow(p) * .44), foot = length(p.xz - uFoot.xy) - uFoot.z, off = (1. - uRoom) * .965 * (1. - min(1., spot(p) * 1.6)), far = r - POOL; a = max(a, .42 * exp(-max(foot, 0.) * 17.));
    vec3 c = mix(vec3(.10, .05, .0) * a, vec3(.022, .020, .026), off) + vec3(.030, .095, .165) * min(uPower, 2.5) * exp(-far * 1.25) * (1. - uRoom) + vec3(.02, .12, .38) * uHot.w / (.35 + dot(p - uHot.xyz, p - uHot.xyz) * .9);
    float all = a + off - a * off, f = uFlash * (.30 + .62 * exp(-far * .9)); o = vec4(mix(min(c, all), vec3(.80, .94, 1.), f), mix(all, 1., f));
  }`;
  // the thin lines from the names to their elements: on the water, so the arm passes in front of them
  const LVS = `#version 300 es
  uniform vec4 uAB; uniform vec2 uPx; uniform float uThick; out float s;
  void main() { vec2 a = uAB.xy, b = uAB.zw, d = normalize(b - a); float v = float(gl_VertexID >> 1) * 2. - 1.; s = v * (uThick + 1.); vec2 p = mix(a, b, float(gl_VertexID & 1)) + vec2(-d.y, d.x) * s; gl_Position = vec4((p / uPx * 2. - 1.) * vec2(1., -1.), 0., 1.); }`, LFS = `#version 300 es
  precision highp float; in float s; uniform float uThick, uInkA; out vec4 o; void main() { o = vec4(uInkA * smoothstep(uThick + .5, uThick - .5, abs(s))); }`;
  // a wet spot on the floor
  const DVS = `#version 300 es
  uniform mat4 uVP; uniform vec4 uAt; out vec2 q; void main() { q = vec2(gl_VertexID & 1, gl_VertexID >> 1) * 2. - 1.; gl_Position = uVP * vec4(uAt.x + q.x * uAt.w, uAt.y, uAt.z + q.y * uAt.w, 1.); }`, DFS = `#version 300 es
  precision highp float; in vec2 q; uniform float uInkA; out vec4 o; void main() { float r = length(q) + .10 * sin(atan(q.y, q.x) * 3. + 1.); o = vec4(vec3(.20, .10, .0) * .5, 1.) * uInkA * smoothstep(1., .72, r); }`;
  function program(vs, fs, units) {
    const p = gl.createProgram(); for (const [t, s] of [[gl.VERTEX_SHADER, vs], [gl.FRAGMENT_SHADER, fs]]) { const h = gl.createShader(t); gl.shaderSource(h, s); gl.compileShader(h); if (!gl.getShaderParameter(h, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(h)); gl.attachShader(p, h); }
    gl.linkProgram(p); if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(p));
    const u = {}; for (let i = 0, n = gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS); i < n; i++) { const a = gl.getActiveUniform(p, i), k = a.name.replace('[0]', ''); u[k] = gl.getUniformLocation(p, a.name); }
    gl.useProgram(p); ['uWave', 'uBed', 'uGlow', 'uDeep', 'uLive', 'uWeb', 'uName', 'uFlux'].forEach((k, i) => { if (u[k]) gl.uniform1i(u[k], i); }); return { p, u };       // each texture has its own unit, for good
  }
  let bed, under, air, water, floor, net, thread, spot; try { bed = program(VS, UNDER.replace('precision highp float;', 'precision highp float;\n  #define BED')); under = program(VS, UNDER); air = program(VS, AIR); water = program(WVS, WATER); floor = program(FULL, FLOORS); net = program(CVS, CFS); thread = program(LVS, LFS); spot = program(DVS, DFS); } catch (e) { console.error(e); return; }

  // Everything that never moves is drawn once, slowly and well, into the bed: lamplight, core light and depth.
  // What does move under water (rods, gripper, bubbles) is drawn each frame into `live`.
  const kept = {}, texture = (unit, w, h, fmt = gl.RGBA8, f = gl.RGBA, t = gl.UNSIGNED_BYTE, filter = gl.LINEAR) => { const x = gl.createTexture(); gl.activeTexture(gl.TEXTURE0 + unit); gl.bindTexture(gl.TEXTURE_2D, x); gl.texImage2D(gl.TEXTURE_2D, 0, fmt, w, h, 0, f, t, null); for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, filter], [gl.TEXTURE_MAG_FILTER, filter], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v); return x; };

  // ---------- shapes ----------
  const rgb = h => [1, 3, 5].map(i => (parseInt(h.slice(i, i + 2), 16) / 255) ** 2.2);
  const mat = (hex, metal, rough, own = 0) => [...rgb(hex), metal, rough, own];
  const STEEL = mat('#dcdbd7', 1, .30), SATIN = mat('#7f868d', 1, .55), ALU = mat('#7d868d', .0, .7), PAINT = mat('#f3e6c6', 0, .30), RUBBER = mat('#241a10', 0, .55), GROOVE = mat('#1d1711', 0, .7), FUEL = mat('#f04a14', 0, .42, .34), GRIP = mat('#ff6414', 0, .30, 1.6), CONCRETE = mat('#a9a69a', 0, .9), ENAMEL = mat('#fbf0d6', 0, .35), PLATE = mat('#39424c', 0, .8), GRAPHITE = mat('#6d7780', 0, .8), ACCENT = mat('#ff6a1a', 0, .32), LENS = mat('#fff0cf', 0, .3, 14);
  let loose = false;                                           // while true, shapes come back as bare numbers, to be put together by `weld`
  function mesh(v, idx, inst) {
    if (loose) return { v, idx };
    const a = gl.createVertexArray(); gl.bindVertexArray(a); gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(v), gl.STATIC_DRAW);
    for (const [i, n, o] of [[0, 3, 0], [1, 3, 12], [2, 4, 24], [3, 2, 40]]) { gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, n, gl.FLOAT, false, 48, o); }
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, new Uint32Array(idx), gl.STATIC_DRAW);
    if (inst) { gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(inst), gl.STATIC_DRAW); gl.enableVertexAttribArray(4); gl.vertexAttribPointer(4, 3, gl.FLOAT, false, 0, 0); gl.vertexAttribDivisor(4, 1); }
    gl.bindVertexArray(null); return { a, n: idx.length, c: inst ? inst.length / 3 : 0 };
  }
  // spin an outline round the y axis: points are [radius, y, material of the piece that starts here]; shallow corners are smoothed
  function lathe(pts, n = 28, inst) {
    const v = [], idx = [], ns = []; for (let i = 0; i < pts.length - 1; i++) { const dr = pts[i + 1][0] - pts[i][0], dy = pts[i + 1][1] - pts[i][1], l = Math.hypot(dr, dy) || 1; ns.push([-dy / l, dr / l]); }
    let m = pts[0][2]; for (let i = 0; i < pts.length - 1; i++) {
      m = pts[i][2] || m; const s = ns[i], soft = o => o && o[0] * s[0] + o[1] * s[1] > .72 ? [(s[0] + o[0]) / 2, (s[1] + o[1]) / 2] : s, e = [soft(ns[i - 1]), soft(ns[i + 1])], at = v.length / 12;
      for (let j = 0; j <= n; j++) { const a = j / n * Math.PI * 2, c = Math.cos(a), q = Math.sin(a); for (const k of [0, 1]) { const [r, y] = pts[i + k], [nr, ny] = e[k]; v.push(r * c, y, r * q, nr * c, ny, nr * q, ...m); } if (j < n) { const b = at + j * 2; idx.push(b, b + 1, b + 2, b + 2, b + 1, b + 3); } }
    } return mesh(v, idx, inst);
  }
  const bead = (r, m, y = 0) => { const p = []; for (let i = 0; i <= 10; i++) { const a = i / 10 * Math.PI; p.push([Math.sin(a) * r + 1e-4, y + Math.cos(a) * r, m]); } return p; };
  function block(w, h, d, b, m, taper = 1) {                   // a box with rounded edges
    const v = [], idx = [], H = [w / 2, h / 2, d / 2], steps = s => [-s, -s + b * .3, -s + b, s - b, s - b * .3, s];
    for (let ax = 0; ax < 3; ax++) for (const sg of [-1, 1]) { const u = (ax + 1) % 3, w2 = (ax + 2) % 3, at = v.length / 12;
      for (const i of steps(H[u])) for (const j of steps(H[w2])) { const q = []; q[ax] = sg * H[ax]; q[u] = i; q[w2] = j; const c = q.map((x, k) => clamp(x, -H[k] + b, H[k] - b)), n = norm(sub(q, c)), p = add(c, n, b), k = lerp(taper, 1, clamp(p[1] / h + .5, 0, 1)); v.push(p[0] / k, p[1], p[2] / k, ...n, ...m); }
      for (let i = 0; i < 5; i++) for (let j = 0; j < 5; j++) { const a = at + i * 6 + j; idx.push(a, a + 1, a + 6, a + 6, a + 1, a + 7); } }
    return mesh(v, idx);
  }
  // our three: the same handle, but each its own colour, ribs and name
  const element = (color, n) => {
    const p = [...bead(.066, GRIP).slice(0, 9), [.026, -.058, STEEL], [.026, -.135, STEEL], [.060, -.137, color], [.069, -.146, color], [.069, -.225, color], [.064, -.229, GROOVE], [.064, -.245, STEEL], [.069, -.249, STEEL], [.070, -.60, GROOVE], [.062, -.605, GROOVE], [.062, -.615, color]], a = .615, h = (1.60 - a) / n;
    for (let i = 0; i < n; i++) { const y = -a - i * h; p.push([.064, y, color], [.0675, y - .008, color], [.0675, y - h + .014, color], [.064, y - h + .006, GROOVE], [.060, y - h + .006, GROOVE], [.060, y - h, GROOVE]); }
    p.push([.062, -1.61, GROOVE], [.070, -1.615, STEEL], [.070, -1.80, STEEL], [.066, -1.825, STEEL], [.034, -LEN + .02, STEEL], [.026, -LEN + .006, STEEL], [.0001, -LEN, STEEL]); return lathe(p, 32);
  };
  const theirs = [[1e-4, .062, SATIN], [.014, .060, SATIN], [.017, .054, SATIN], [.017, .004, SATIN], [.052, 0, SATIN], [.060, -.006, SATIN], [.063, -.016, SATIN], [.063, -.07, GROOVE], [.058, -.072, GROOVE], [.058, -.082, SATIN], [.063, -.084, SATIN], [.063, -.30, SATIN], [.063, -1.62, SATIN]];
  function weld(parts) {                                       // several shapes, each in its own place, as one rigid piece
    loose = true; const list = parts(); loose = false; const v = [], idx = []; for (const [g, M] of list) {
      const at = v.length / 12; for (let i = 0; i < g.v.length; i += 12) { const a = g.v.slice(i, i + 12); if (M) for (const [o, w] of [[0, 1], [3, 0]]) { const [x, y, z] = [a[o], a[o + 1], a[o + 2]]; for (let c = 0; c < 3; c++) a[o + c] = M[c] * x + M[4 + c] * y + M[8 + c] * z + M[12 + c] * w; } v.push(...a); }
      for (const k of g.idx) idx.push(k + at);
    } return mesh(v, idx);
  }
  // Sculpting. A shape is a function that says how far a point is from its surface; two of them can be run together with a soft fillet, the way a casting is.
  // The surface is found on a grid, then every point is slid onto it exactly, so it's as smooth as the function is.
  const fuse = (a, b, k) => { const h = Math.max(k - Math.abs(a - b), 0) / k; return Math.min(a, b) - h * h * k / 4; }, carve = (a, b, k) => -fuse(-a, b, k), out2 = (a, b) => Math.min(Math.max(a, b), 0) + Math.hypot(Math.max(a, 0), Math.max(b, 0));
  const drum = (x, y, z, r, h, e) => out2(Math.hypot(x, y) - r + e, Math.abs(z) - h + e) - e, brick = (x, y, z, a, b, c, e) => { const q = [Math.abs(x) - a + e, Math.abs(y) - b + e, Math.abs(z) - c + e]; return Math.min(Math.max(...q), 0) + Math.hypot(Math.max(q[0], 0), Math.max(q[1], 0), Math.max(q[2], 0)) - e; };
  function sculpt(f, lo, hi, m, cell = .021) {
    const n = [0, 1, 2].map(i => Math.ceil((hi[i] - lo[i]) / cell) + 2), [a, b, c] = n, val = new Float32Array(a * b * c), id = new Int32Array(a * b * c).fill(-1), v = [], idx = [], o = lo.map(x => x - cell / 2), E = .0015, at = (i, j, k) => i + a * (j + b * k);
    for (let k = 0; k < c; k++) for (let j = 0; j < b; j++) for (let i = 0; i < a; i++) val[at(i, j, k)] = f(o[0] + i * cell, o[1] + j * cell, o[2] + k * cell);
    const slope = p => V(f(p[0] + E, p[1], p[2]) - f(p[0] - E, p[1], p[2]), f(p[0], p[1] + E, p[2]) - f(p[0], p[1] - E, p[2]), f(p[0], p[1], p[2] + E) - f(p[0], p[1], p[2] - E)).map(x => x / (2 * E));
    for (let k = 0; k < c - 1; k++) for (let j = 0; j < b - 1; j++) for (let i = 0; i < a - 1; i++) {
      let s0 = 0, s1 = 0, s2 = 0, hits = 0; for (const [x, y, z, X_, Y_, Z_] of EDGES) { const u = val[at(i + x, j + y, k + z)], w = val[at(i + X_, j + Y_, k + Z_)]; if (u < 0 === w < 0) continue; const t = u / (u - w); s0 += x + (X_ - x) * t; s1 += y + (Y_ - y) * t; s2 += z + (Z_ - z) * t; hits++; }
      if (!hits) continue; let p = V(o[0] + (i + s0 / hits) * cell, o[1] + (j + s1 / hits) * cell, o[2] + (k + s2 / hits) * cell), g; for (let t = 0; t < 3; t++) { g = slope(p); const l = dot(g, g) || 1; p = add(p, g, -clamp(f(...p) / l, -cell, cell)); }
      g = norm(slope(p)); id[at(i, j, k)] = v.length / 12; v.push(...p, ...g, ...(m.call ? m(p) : m));
    }
    const quad = (p, q, r, w) => { if (p >= 0 && q >= 0 && r >= 0 && w >= 0) idx.push(p, q, r, r, q, w); };
    for (let k = 1; k < c - 1; k++) for (let j = 1; j < b - 1; j++) for (let i = 1; i < a - 1; i++) { const u = val[at(i, j, k)] < 0; if (u !== val[at(i + 1, j, k)] < 0) quad(id[at(i, j - 1, k - 1)], id[at(i, j, k - 1)], id[at(i, j - 1, k)], id[at(i, j, k)]); if (u !== val[at(i, j + 1, k)] < 0) quad(id[at(i - 1, j, k - 1)], id[at(i, j, k - 1)], id[at(i - 1, j, k)], id[at(i, j, k)]); if (u !== val[at(i, j, k + 1)] < 0) quad(id[at(i - 1, j - 1, k)], id[at(i, j - 1, k)], id[at(i - 1, j, k)], id[at(i, j, k)]); }
    return mesh(v, idx);
  }
  const EDGES = []; for (let i = 0; i < 8; i++) for (const b of [1, 2, 4]) if (!(i & b)) { const j = i | b; EDGES.push([i & 1, i >> 1 & 1, i >> 2, j & 1, j >> 1 & 1, j >> 2]); }
  const can = (r, y0, y1, b, m, end = m) => { const p = [[1e-4, y1, end], [r - b, y1, m]]; for (let i = 1; i <= 5; i++) { const a = i / 5 * Math.PI / 2; p.push([r - b + b * Math.sin(a), y1 - b + b * Math.cos(a), m]); } for (let i = 0; i <= 5; i++) { const a = i / 5 * Math.PI / 2; p.push([r - b + b * Math.cos(a), y0 + b - b * Math.sin(a), i < 5 ? m : end]); } p.push([1e-4, y0, end]); return lathe(p, 48); };      // a drum with rounded rims
  const X = V(1, 0, 0), Y = V(0, 1, 0), Z = V(0, 0, 1), at = (x, y, z, up = Y, side = X) => place(V(x, y, z), up, side);

  // ---------- the robot: six axes. Lengths are between the axes ----------
  const RISE = .88, A1 = .18, L2 = 1.86, A3 = .09, L4 = 1.84, L6 = .55, L3 = Math.hypot(A3, L4), PHI = Math.atan2(A3, L4), SPLIT = .56;      // SPLIT: where the forearm divides, and its front half can roll
  const WHITE = mat('#d0d5d8', 0, .25), JOINT = mat('#1d2024', 0, .36), GREY = mat('#a3a9ae', .55, .36);
  // the demon core: two half-shells of beryllium, a ball of plutonium, and a screwdriver
  const RAD = .235, AJAR = .56, STEM = .34, SLANT = .33, BERYL = mat('#aeb3b7', .80, .28), INNER = mat('#8b9094', .55, .42), PLUTO = mat('#e0d3b4', .55, .26), HANDLE = mat('#d81f14', 0, .16, .25);
  const shell = [...[...Array(15)].map((_, i) => { const a = Math.PI / 2 - i / 14 * Math.PI / 2; return [Math.sin(a) * RAD + 1e-4, -Math.cos(a) * RAD, BERYL]; })].reverse(), bowl = [...Array(11)].map((_, i) => { const a = i / 10 * Math.PI / 2; return [.128 * Math.cos(a) + 1e-4, -.128 * Math.sin(a), INNER]; });
  const half = [...bowl.slice().reverse().map(p => p), [RAD - .008, 0, BERYL], [RAD, -.008, BERYL], ...shell.slice().reverse().slice(1)];
  const spots = [], slots = CONTROL.flatMap(([x, z]) => [x, TOP - .075, z]); for (const [x, z] of ELEMENTS) if (!(Math.abs(z) < 1e-6 && (Math.abs(x) < 1e-6 || Math.abs(Math.abs(x) - 3 * PITCH) < 1e-6))) spots.push(x, TOP - .062, z);
  const holes = []; for (let i = 0; i < 40; i++) { const a = (i + .5) / 40 * Math.PI * 2; holes.push(Math.cos(a) * 1.30, TOP - .055, Math.sin(a) * 1.30); }
  const RED = mat('#d3140c', 0, .20, .12), BEAMS = [2.62, -.50], PIPE = [1.62, -1.55], RACK = { x: -1.62, z: -1.24, a: -.92, y: -1.62 }, OLD = [1, 1, 1, 0, 1, 1, 0, 1], rackAt = (x, y, z, dx, dz) => { const c = Math.cos(RACK.a), q = Math.sin(RACK.a); return place(V(RACK.x + (x + dx) * c + (z + dz) * q, y, RACK.z - (x + dx) * q + (z + dz) * c), Y, V(c, 0, -q)); }, cellAt = (i, j) => [(i - .5) * .225, (j - 1.5) * .225];      // spent fuel, waiting in its rack against the wall
  const SHAPES = {
    rods: [element(mat('#1f74ea', 0, .38, .42), 5), element(FUEL, 11), element(mat('#ffc414', 0, .40, .30), 3)], core: lathe(theirs, 18, spots),
    reflector: lathe([[1.10, TOP - 1.70, GRAPHITE], [1.10, TOP - .10, ALU], [1.115, TOP - .085, ALU], [1.20, TOP - .085, ALU], [1.205, TOP - .062, ALU], [1.395, TOP - .062, ALU], [1.40, TOP - .085, ALU], [1.50, TOP - .085, ALU], [1.52, TOP - .105, ALU], [1.52, TOP - 1.45, ALU], [1.60, TOP - 1.47, ALU], [1.60, FLOOR, ALU]], 96),
    holes: lathe([[1e-4, .0, GROOVE], [.030, .0, GROOVE], [.030, -.001, GROOVE]], 14, holes),
    slots: lathe([[1e-4, 0, GROOVE], [.074, 0, GROOVE], [.074, .010, ALU], [.082, .010, ALU], [.082, -.02, ALU]], 20, slots),
    control: lathe([[1e-4, 0, STEEL], [.024, -.002, STEEL], [.026, -.012, STEEL], [.026, -.045, STEEL], [.052, -.055, GROOVE], [.060, -.065, GROOVE], [.060, -.20, STEEL], [.060, -.225, GROOVE], [.060, -.9, GROOVE]], 24),
    works: weld(() => {
      const list = [], bar = (a, b, r, m) => { const d = sub(b, a); list.push([can(r, 0, len(d), Math.min(.02, r * .3), m), place(a, d, Math.abs(norm(d)[1]) > .9 ? X : Y)]); };
      for (const a of BEAMS) { const c = Math.cos(a), z = Math.sin(a), y = TOP - .74, on_ = r => V(c * r, y, z * r); bar(on_(1.48), on_(POOL + .1), .165, ALU); bar(on_(1.51), on_(1.60), .215, ALU); bar(on_(POOL - .10), on_(POOL + .1), .225, ALU); }      // for letting neutrons out to the experiments
      { const x = PIPE[0], z = PIPE[1]; bar(V(x, FLOOR, z), V(x, -.30, z), .125, ALU); for (const y of [-.34, -1.15, -2.0]) bar(V(x, y, z), V(x, y + .09, z), .155, ALU); }
      for (let i = 0; i < 2; i++) for (let j = 0; j < 4; j++) { const [x, z] = cellAt(i, j); for (const [dx, dz, w, d] of [[-.105, 0, .014, .224], [.105, 0, .014, .224], [0, -.105, .224, .014], [0, .105, .224, .014]]) list.push([block(w, .95, d, .004, ALU), rackAt(x, RACK.y - .475, z, dx, dz)]); if (OLD[j * 2 + i]) { list.push([lathe(theirs, 18), rackAt(x, RACK.y + .02, z, 0, 0)]); } }
      return list;
    }),
    scram: weld(() => [[sculpt((x, y, z) => brick(x, y - .065, z, .245, .075, .235, .045), V(-.27, -.03, -.26), V(.27, .16, .26), WHITE, .018)], [can(.118, .13, .165, .010, JOINT), at(0, 0, -.045)]]),
    knob: lathe([[1e-4, .118, RED], [.050, .114, RED], [.092, .102, RED], [.122, .082, RED], [.134, .060, RED], [.134, .046, RED], [.124, .038, RED], [.070, .034, RED], [.070, -.06, STEEL]], 48),
    lower: lathe([[1e-4, TOP - 1.55, PLATE], [1.12, TOP - 1.55, PLATE]], 48),
    tank: lathe([[1.55, FLOOR, ALU], [POOL, FLOOR, ALU], [POOL, 0.01, ALU]], 128),
    rim: lathe([[POOL, -.02, CONCRETE], [POOL, DECK - .02, ENAMEL], [POOL, DECK + .012, ENAMEL], [POOL + .010, DECK + .022, ENAMEL], [POOL + .070, DECK + .022, ENAMEL], [POOL + .080, DECK + .012, ENAMEL], [POOL + .080, DECK - .03, ENAMEL]], 180),
    base: weld(() => [[sculpt((x, y, z) => fuse(drum(x, z, y - .20, .262 + .018 * clamp(1 - y / .42, 0, 1), .235, .022), brick(x, y - .026, z, .325, .026, .325, .016), .085), V(-.36, -.04, -.36), V(.36, .46, .36), WHITE)], [can(.250, .42, .462, .006, JOINT)], ...[-1, 1].flatMap(a => [-1, 1].map(b => [can(.022, .045, .060, .005, GREY), at(a * .262, 0, b * .262)]))]),
    turret: sculpt((x, y, z) => { const t = clamp((y - .56) / (RISE - .56), 0, 1); return fuse(drum(x, z, y - .512, .262, .058, .026), brick(x - A1 * t, y - .72, z, .165 - .02 * t, .20, .125, .10), .15); }, V(-.30, .43, -.30), V(.42, .96, .30), WHITE),
    upper: sculpt((x, y, z) => {
      const t = clamp(x / L2, 0, 1), k = smooth(t / .42), q = smooth((t - .60) / .40), w = lerp(lerp(.185, .112, k), .150, q), h = lerp(lerp(.150, .098, k), .112, q), e = x - t * L2, l = Math.hypot((y + .040 * Math.sin(Math.PI * t)) / w, z / h, e / .12); return fuse(drum(x, y, z, .222, .182, .075), (l - 1) * h, .13);
    }, V(-.26, -.26, -.21), V(L2 + .15, .26, .21), WHITE),
    elbow: sculpt((x, y, z) => { const t = clamp((x + .1) / .65, 0, 1), a = lerp(.150, .126, t); return fuse(drum(x, y, z, .176, .160, .070), Math.max(brick(x - .10, y - A3, z, .60, a, a, a * .72), x - SPLIT + .006), .10); }, V(-.55, -.21, -.19), V(SPLIT + .02, .27, .19), WHITE),
    tube: weld(() => [[sculpt((x, y, z) => { const t = clamp((y - SPLIT) / (L4 - SPLIT), 0, 1), a = lerp(.126, .106, smooth(t * 1.1)), end = L4 + .100, mid = .2; return carve(Math.max(brick(x, y - (end + mid) / 2, z, a, (end - mid) / 2, a, a * lerp(.72, .92, t)), SPLIT + .006 - y), brick(x, y - L4 - .20, z, .062, .36, .3, .02), .012); }, V(-.15, SPLIT - .02, -.15), V(.15, L4 + .13, .15), WHITE, .018)], [can(.112, SPLIT - .03, SPLIT + .03, .004, JOINT)]]),
    wrist: weld(() => [[sculpt((x, y, z) => fuse(drum(x, y, z, .090, .058, .014), drum(y, z, x - .09, .066, .085, .014), .05), V(-.11, -.11, -.08), V(.19, .11, .08), JOINT, .014)], [can(.074, .168, .197, .008, GREY), at(0, 0, 0, X, Y)]]),
    tool: weld(() => [[sculpt((x, y, z) => fuse(brick(x, y - .258, z, .158, .058, .066, .036), drum(x, z, y - .32, .066, .04, .01), .05), V(-.18, .18, -.09), V(.18, .38, .09), WHITE, .014)], [block(.30, .016, .070, .006, JOINT), at(0, .197, 0)], [can(.026, .183, .192, .004, LENS)]]),
    finger: weld(() => [[block(.044, .040, .084, .010, JOINT), at(.024, .176, 0)], [block(.024, .205, .064, .011, GREY, .82), at(.020, .068, 0)], [block(.014, .066, .056, .006, RUBBER), at(.006, .002, 0)]]),
    cup: weld(() => [[lathe(half, 64)], [can(.030, -.10, -.02, .012, STEEL), at(-RAD - .005, .05, 0, Z)]]),
    lid: weld(() => [[lathe(half, 64), at(RAD, 0, 0, V(0, -1, 0))], [can(.018, RAD - .02, RAD + .035, .004, STEEL), at(RAD, 0, 0)], [lathe(bead(.044, STEEL, RAD + .055), 24), at(RAD, 0, 0)]]),      // hinged at its own origin
    pluto: lathe(bead(.112, PLUTO), 40),
    driver: weld(() => [[lathe([[1e-4, .150, HANDLE], [.024, .148, HANDLE], [.038, .138, HANDLE], [.044, .120, HANDLE], [.044, .090, HANDLE], [.041, .088, JOINT], [.041, .080, JOINT], [.044, .078, HANDLE], [.043, -.030, HANDLE], [.036, -.060, HANDLE], [.040, -.080, HANDLE], [.038, -.092, HANDLE], [.022, -.098, STEEL], [.020, -.118, STEEL], [.0125, -.120, STEEL], [.0125, -STEM + .05, STEEL], [.010, -STEM + .04, STEEL], [1e-4, -STEM + .04, STEEL]], 32)], [block(.012, .07, .040, .003, STEEL), at(0, -STEM + .030, 0)]]),
    cone: lathe([[.07, 0, LENS], [.07 + .21 * 1.9, -1.9, LENS]], 40),
  };
  const DISC = mesh((() => { const v = [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]; for (let i = 0; i <= 128; i++) { const a = i / 128 * Math.PI * 2; v.push(Math.cos(a) * POOL, 0, Math.sin(a) * POOL, 0, 1, 0, 0, 0, 0, 0, 0, 0); } return v; })(), (() => { const x = []; for (let i = 1; i <= 128; i++) x.push(0, i, i + 1); return x; })());
  const SPRAY = (() => {                                        // one ball, drawn many times: place, speed and size come from a buffer
    const m = lathe(bead(1, mat('#bfe4ff', 0, .05)), 12), b = gl.createBuffer(), data = new Float32Array(240 * 7); gl.bindVertexArray(m.a); gl.bindBuffer(gl.ARRAY_BUFFER, b); gl.bufferData(gl.ARRAY_BUFFER, data.byteLength, gl.DYNAMIC_DRAW);
    for (const [i, n, o] of [[4, 3, 0], [5, 4, 12]]) { gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, n, gl.FLOAT, false, 28, o); gl.vertexAttribDivisor(i, 1); } gl.bindVertexArray(null); return { a: m.a, n: m.n, b, data };
  })();
  {                                                            // the names, engraved
    const c = document.createElement('canvas'), x = c.getContext('2d'), n = texture(6, 512, 1024); c.width = 512; c.height = 1024; x.fillStyle = '#000'; x.fillRect(0, 0, 512, 1024); x.fillStyle = '#fff'; x.textBaseline = 'middle'; x.font = '700 92px "Helvetica Neue", Helvetica, Arial, sans-serif';
    ['LINKEDIN', 'RESUME', 'PROJECTS', 'MORANDO', 'SCRAM'].forEach((w, i) => { x.font = (i === 3 ? 'italic 800' : '700') + ' 92px "Helvetica Neue", Helvetica, Arial, sans-serif'; const k = Math.min(1, 470 / x.measureText(w).width); x.save(); x.translate(16, 128 * i + 68); x.scale(k, 1); x.fillText(w, 0, 0); x.restore(); });
    gl.activeTexture(gl.TEXTURE6); gl.bindTexture(gl.TEXTURE_2D, n); gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA8, gl.RGBA, gl.UNSIGNED_BYTE, c); gl.generateMipmap(gl.TEXTURE_2D); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR);
  }
  const EMPTY = gl.createVertexArray(), ONE = place(V(0, 0, 0), V(0, 1, 0));

  // ---------- the camera: at the railing, looking down ----------
  const PITCHDOWN = 49 * Math.PI / 180, DIST = 10, AT = V(0, -.1, 0), back = V(0, Math.sin(PITCHDOWN), Math.cos(PITCHDOWN)), upv = V(0, Math.cos(PITCHDOWN), -Math.sin(PITCHDOWN)), right = V(1, 0, 0), eye = add(AT, back, DIST);
  let W = 1, H = 1, dpr = 1, F = 1, cx = 0, cy = 0, wide = true, coarse = 0, VP = null, box = { x: 0, y: 0, w: 1, h: 1 };
  const project = p => { const d = sub(p, eye), z = -dot(d, back); return [cx + F * d[0] / z, cy - F * dot(d, upv) / z, z]; };
  const ray = (x, y) => add(add(sub(V(0, 0, 0), back), right, (x - cx) / F), upv, (cy - y) / F);
  function camera() {
    const n = NEAR, f = FAR, ox = 2 * cx / W - 1, oy = 1 - 2 * cy / H, a = 2 * F / W, b = 2 * F / H, rows = [[...right, -dot(right, eye)], [...upv, -dot(upv, eye)], [...back, -dot(back, eye)]];
    const X = rows[0].map((v, i) => a * v - ox * rows[2][i]), Y = rows[1].map((v, i) => b * v - oy * rows[2][i]), Z = rows[2].map((v, i) => -(f + n) / (f - n) * v - (i === 3 ? 2 * f * n / (f - n) : 0)), Q = rows[2].map(v => -v);
    VP = new Float32Array(16); for (let i = 0; i < 4; i++) { VP[i * 4] = X[i]; VP[i * 4 + 1] = Y[i]; VP[i * 4 + 2] = Z[i]; VP[i * 4 + 3] = Q[i]; }
  }
  const deepColour = gl.getExtension('EXT_color_buffer_float') || gl.getExtension('EXT_color_buffer_half_float'), WEBS = gl.createFramebuffer(); { const x = deepColour ? texture(5, 512, 512, gl.RGBA16F, gl.RGBA, gl.HALF_FLOAT) : texture(5, 512, 512); gl.bindFramebuffer(gl.FRAMEBUFFER, WEBS); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, x, 0); }
  const NETS = (() => { const i = new Uint32Array((NET - 1) ** 2 * 6); let n = 0; for (let y = 0; y < NET - 1; y++) for (let x = 0; x < NET - 1; x++) { const a = y * NET + x; i.set([a, a + 1, a + NET, a + NET, a + 1, a + NET + 1], n); n += 6; } const a = gl.createVertexArray(); gl.bindVertexArray(a); gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, i, gl.STATIC_DRAW); gl.bindVertexArray(null); return { a, n }; })();
  const samples = Math.min(4, gl.getParameter(gl.MAX_SAMPLES));
  function target(name, w, h, units, deep) {                   // a multisampled buffer and the texture(s) it is resolved into
    const old = kept[name]; if (old) { old.tx.forEach(t => gl.deleteTexture(t)); old.rb.forEach(r => gl.deleteRenderbuffer(r)); old.fb.forEach(f => gl.deleteFramebuffer(f)); }
    const t = kept[name] = { w, h, tx: [], rb: [], fb: [], out: [] }, store = (fmt, at) => { const r = gl.createRenderbuffer(); gl.bindRenderbuffer(gl.RENDERBUFFER, r); gl.renderbufferStorageMultisample(gl.RENDERBUFFER, samples, fmt, w, h); gl.framebufferRenderbuffer(gl.FRAMEBUFFER, at, gl.RENDERBUFFER, r); t.rb.push(r); }, frameb = () => { const f = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, f); t.fb.push(f); return f; };
    t.ms = frameb(); units.forEach((_, i) => store(gl.RGBA8, gl.COLOR_ATTACHMENT0 + i)); store(gl.DEPTH_COMPONENT24, gl.DEPTH_ATTACHMENT); gl.drawBuffers(units.map((_, i) => gl.COLOR_ATTACHMENT0 + i));
    units.forEach((u, i) => { t.out.push(frameb()); const x = texture(u, w, h); t.tx.push(x); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, x, 0); if (deep && !i) { const d = texture(deep, w, h, gl.DEPTH_COMPONENT24, gl.DEPTH_COMPONENT, gl.UNSIGNED_INT, gl.NEAREST); t.tx.push(d); gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, d, 0); } gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT); });
    return t;
  }
  function resolve(t, r, deep) {                               // r: only this part of it
    r = r || [0, 0, t.w, t.h]; gl.bindFramebuffer(gl.READ_FRAMEBUFFER, t.ms);
    t.out.forEach((f, i) => { gl.readBuffer(gl.COLOR_ATTACHMENT0 + i); gl.bindFramebuffer(gl.DRAW_FRAMEBUFFER, f); gl.blitFramebuffer(r[0], r[1], r[2], r[3], r[0], r[1], r[2], r[3], gl.COLOR_BUFFER_BIT | (deep && !i ? gl.DEPTH_BUFFER_BIT : 0), gl.NEAREST); });
  }

  // ---------- sound: made here, not recorded, and off until you turn it on ----------
  const sound = (() => {
    let A = null, out, noise, hum, on_ = false, lastS = 0, lastM = 0; const btn = $('#sound'), t = () => A.currentTime;
    const tone = (type, f0, f1, d, g, wait = 0) => { const o = A.createOscillator(), a = A.createGain(), s = t() + wait; o.type = type; o.frequency.setValueAtTime(f0, s); o.frequency.exponentialRampToValueAtTime(f1, s + d); a.gain.setValueAtTime(0, s); a.gain.linearRampToValueAtTime(g, s + .004); a.gain.exponentialRampToValueAtTime(.0004, s + d); o.connect(a).connect(out); o.start(s); o.stop(s + d + .02); };
    const hiss = (type, f0, f1, q, d, g, rise = .005) => { const n = A.createBufferSource(), f = A.createBiquadFilter(), a = A.createGain(), s = t(); n.buffer = noise; f.type = type; f.Q.value = q; f.frequency.setValueAtTime(f0, s); f.frequency.exponentialRampToValueAtTime(f1, s + d); a.gain.setValueAtTime(0, s); a.gain.linearRampToValueAtTime(g, s + rise); a.gain.exponentialRampToValueAtTime(.0004, s + d); n.connect(f).connect(a).connect(out); n.start(s, Math.random()); n.stop(s + d + .02); };
    function build() {
      A = new (window.AudioContext || window.webkitAudioContext)(); out = A.createGain(); out.gain.value = 0; const c = A.createDynamicsCompressor(); out.connect(c).connect(A.destination);
      noise = A.createBuffer(1, A.sampleRate * 3, A.sampleRate); const d = noise.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
      const g = A.createGain(), f = A.createBiquadFilter(), o = [[1, 'sawtooth', .30], [1.006, 'sawtooth', .30], [2, 'sine', .5]].map(([k, type, v]) => { const s = A.createOscillator(), a = A.createGain(); s.type = type; a.gain.value = v; s.connect(a).connect(f); s.start(); return [s, k]; }); f.type = 'lowpass'; f.frequency.value = 220; f.Q.value = 2; g.gain.value = .0; f.connect(g).connect(out); hum = { o, f, g };
    }
    const play = f => (...a) => { if (on_ && A.state === 'running') f(...a); };
    function turn(v) { on_ = v; if (v && !A) build(); if (v) A.resume(); if (A) { out.gain.cancelScheduledValues(t()); out.gain.setTargetAtTime(v ? .8 : 0, t(), .06); if (!v) setTimeout(() => { if (!on_) A.suspend(); }, 500); } btn.setAttribute('aria-pressed', v); btn.textContent = v ? 'Sound: on' : 'Sound: off'; }
    if (btn && !reduce && (window.AudioContext || window.webkitAudioContext)) { btn.hidden = false; btn.addEventListener('click', () => turn(!on_)); document.addEventListener('visibilitychange', () => { if (A && on_) document.hidden ? A.suspend() : A.resume(); }); }
    return {
      hum: play((p, pull, charge, out_) => { const k = 1 + .55 * out_ + .25 * pull + 1.5 * charge * charge, n = t(); for (const [s, m] of hum.o) s.frequency.setTargetAtTime(52 * k * m, n, .05); hum.f.frequency.setTargetAtTime(150 + 170 * p + 500 * pull + 1500 * charge, n, .06); hum.g.gain.setTargetAtTime(open ? 0 : .055 + .05 * pull + .16 * charge, n, .08); }),
      clink: play(() => { tone('sine', 215, 140, .10, .055); hiss('lowpass', 520, 260, .7, .07, .035, .012); }),      // a soft, rubbery touch
      clunk: play(v => { tone('sine', 120, 46, .28, .55 * v); for (const [f, g] of [[312, .10], [523, .07], [871, .05], [1390, .025]]) tone('triangle', f, f * .985, .20 + 60 / f, g * v); hiss('lowpass', 1800, 300, 1, .07, .35 * v); }),
      splash: play(s => { if (t() - lastS < .05) return; lastS = t(); const v = clamp(s / 2.4, .08, 1); hiss('bandpass', 900 + 500 * v, 380, .8, .22 + .40 * v, .40 * v, .012); hiss('highpass', 3200, 2400, .7, .16 + .25 * v, .10 * v, .02); for (let i = 0; i < 2 + v * 5; i++) { const f = rand(420, 1100); tone('sine', f, f * rand(1.3, 1.8), .06, .035 * v, .05 + Math.random() * .35 * (.4 + v)); } }),
      knock: play(v => { if (t() - lastM < .06) return; lastM = t(); tone('sine', 190, 120, .12, .20 * v); tone('triangle', 640, 610, .22, .035 * v); hiss('lowpass', 900, 300, .8, .05, .06 * v, .004); }),      // metal, set down
      snap: play(() => { tone('sine', 170, 62, .22, .42); tone('triangle', 742, 735, .5, .06); tone('triangle', 1115, 1106, .34, .03); hiss('lowpass', 1500, 320, .9, .06, .22, .003); }),      // the two halves shutting
      tick: play(() => hiss('bandpass', 1900, 1500, 2, .012, .16, .001)),      // a counter, somewhere in the room
      boom: play(() => { tone('sine', 210, 30, 1.3, .7); hiss('lowpass', 2600, 90, .8, 1.5, .55, .02); hiss('bandpass', 500, 2600, 1.2, .5, .10, .2); }),
    };
  })();

  // ---------- the pages ----------
  const viewer = $('#viewer'), closeBtn = viewer.querySelector('.close'), pdf = viewer.querySelector('.pdf'), card = viewer.querySelector('.card'), curl = viewer.querySelector('.curl'), PAGES = {};
  for (const [k, name] of [['resume', 'Resume'], ['projects', 'Projects']]) PAGES[k] = { k, name, src: `${k}/?embed`, frame: viewer.querySelector(`[data-doc="${k}"]`), ready: false, wait: [] };
  function load(p) {
    if (p.frame.getAttribute('src')) return;
    p.frame.addEventListener('load', () => {
      const w = p.frame.contentWindow, d = p.frame.contentDocument;
      d.documentElement.classList.add('waiting'); d.addEventListener('click', e => { if (!e.composedPath().some(n => n.matches && n.matches('#sheet, .zoom-btn'))) closePage(); });      // a click beside the page
      d.addEventListener('keydown', e => { if (e.key === 'Escape') closePage(true); });
      w.addEventListener('doczoom', e => { viewer.classList.toggle('zoomed', e.detail); if (!e.detail && stale) refit(); });
      const go = () => { p.ready = true; p.wait.splice(0).forEach(f => f()); };
      Promise.race([d.fonts.ready, new Promise(r => setTimeout(r, 900))]).then(go);
    }, { once: true });
    p.frame.src = p.src;
  }
  const whenReady = (p, f) => { load(p); p.ready ? f() : p.wait.push(f); };
  function paperBox(p) { const b = p.frame.contentDocument.querySelector('.paper').getBoundingClientRect(); return { left: b.left, top: b.top, width: b.width, height: b.height }; }
  let open = null, stale = false;
  function refit() {                                           // the window changed while something is held up: hold it in its new place, and draw again
    if (!show || reduce) return; stale = viewer.classList.contains('zoomed'); if (show.box && !stale) show.box = show.it.page ? paperBox(show.it.page) : card.box; if (show.up) show.up = -.9; wake();
  }
  function showPage(p) {
    open = p; viewer.setAttribute('aria-label', p.name); pdf.hidden = p.k !== 'resume'; if (p.frame) p.frame.contentDocument.documentElement.classList.remove('waiting');
    root.classList.add('away'); viewer.classList.add('open'); viewer.inert = false; closeBtn.focus({ preventScroll: true });
  }
  function closePage(keys) {                                   // keys: closed from the keyboard, so put the focus back where it was
    if (!open) return;
    const p = open; if (p.frame) { const w = p.frame.contentWindow; if (w.docZoom) w.docZoom(false, true); w.document.documentElement.classList.add('waiting'); } open = null; card.classList.remove('ask');
    viewer.classList.remove('open', 'zoomed'); viewer.inert = true; root.classList.remove('away');
    if (keys) links[p.k].focus({ preventScroll: true }); else if (document.activeElement) document.activeElement.blur();
    if (reduce) { if (p.frame) unroll(p.frame, null, 0); show = null; still(); } else if (show) { show.dir = -1; wake(); }
  }
  closeBtn.addEventListener('click', e => closePage(!e.detail));
  // LinkedIn always goes in a tab of its own, never over this one. A browser may refuse to open one that long after the click: then the card stays up, as a link to press.
  const LINKED = { k: 'linkedin', name: 'LinkedIn', frame: null };
  let eager = navigator.vendor === 'Apple Computer, Inc.';      // Safari always refuses, so there it opens straight from the click
  function visit(it) { const w = window.open(it.el.href, '_blank'); if (w) w.opener = null; else eager = true; return !!w; }
  function ask() { card.classList.add('ask'); showPage(LINKED); card.focus({ preventScroll: true }); }
  viewer.addEventListener('click', e => { if (open === LINKED && !e.target.closest('.close')) setTimeout(closePage, 60); });
  for (const t of ['blur', 'visibilitychange']) (t === 'blur' ? window : document).addEventListener(t, () => { if (open === LINKED) closePage(); });      // it did open after all
  addEventListener('keydown', e => { if (e.key === 'Escape') closePage(true); });
  const links = {}; document.querySelectorAll('#rods a').forEach(a => { links[a.dataset.k] = a; });
  function unroll(el, b, t) {                                  // let the page down out of the element: t from 0 to 1
    el.classList.toggle('on', t > 0); if (t >= 1 || t <= 0) { el.style.clipPath = ''; curl.style.opacity = 0; return; }
    const y = b.top + b.height * t, r = Math.max(3, Math.min(15, b.height * .022) * (1 - t * .7)); el.style.clipPath = el === card ? `inset(0 0 ${(1 - t) * 100}% 0)` : `inset(0 0 ${innerHeight - y}px 0)`;
    curl.className = 'curl' + (el === card ? ' blue' : ''); Object.assign(curl.style, { opacity: 1, left: b.left - 1 + 'px', width: b.width + 2 + 'px', top: y - r + 'px', height: r * 2 + 'px' });
  }

  // ---------- where everything goes on the screen ----------
  const title = $('header');
  const ITEMS = [['linkedin', -3 * PITCH], ['resume', 0], ['projects', 3 * PITCH]].map(([k, x]) => ({ k, x, el: links[k], page: PAGES[k], out: 0, v: 0, th: 0, vth: 0, free: false, d: V(0, -1, 0), w: V(0, 0, 0), grip: 0, hover: 0, mag: 0, tight: 0, wet: 1, line: [0, 0, 1, 1], ink: 0, glow: 1, slot: slotOf(x, 0) }));
  let shape = '', later = 0;
  function resize() {
    W = innerWidth; H = innerHeight; wide = W > H * .95; dpr = Math.min([2, 1.5, 1, .75][coarse], devicePixelRatio || 1, Math.sqrt(5e6 / (W * H)));
    const t = title.getBoundingClientRect(); let s;
    if (wide) { s = Math.min(W * .121, H * .2); cx = Math.min(W - s * 3.0 - 14, W * .68); cy = H * .5 + s * .15; } else { s = Math.min(W * .335, (H - t.bottom) * .216); cx = W * .5; cy = Math.min(lerp(t.bottom, H, .5) - s * .28, t.bottom + s * 1.82 + 18); }
    F = s * DIST; camera(); base = wide ? V(2.16, DECK, 2.07) : V(.92, DECK, 2.84); stop.p = wide ? V(-2.42, DECK, 1.96) : V(-.90, DECK, 2.74); { const q = project(add(stop.p, V(0, .15, 0))), w = Math.max(44, s * .52); Object.assign(button.style, { left: q[0] - w / 2 + 'px', top: q[1] - w / 2 + 'px', width: w + 'px', height: w + 'px' }); button.hidden = false; }
    const key = [W, H, dpr, cx, cy, F].map(v => v.toFixed(2)).join(); if (key !== shape) {
      const first = !shape; shape = key; canvas.width = Math.round(W * dpr); canvas.height = Math.round(H * dpr); let a = W, b = H, c = 0, d = 0; for (let i = 0; i < 64; i++) { const p = project([Math.cos(i / 32 * Math.PI) * (POOL + .02), 0, Math.sin(i / 32 * Math.PI) * (POOL + .02)]); a = Math.min(a, p[0]); c = Math.max(c, p[0]); b = Math.min(b, p[1]); d = Math.max(d, p[1]); }
      a = Math.max(0, Math.floor(a * dpr) - 2); c = Math.min(canvas.width, Math.ceil(c * dpr) + 2); b = Math.max(0, Math.floor(b * dpr) - 2); d = Math.min(canvas.height, Math.ceil(d * dpr) + 2); box = { x: a, y: canvas.height - d, w: c - a, h: d - b };
      const q = Math.min(1, [1.6, 1.1, .8, .6][coarse] / dpr), w = Math.round(box.w * q), h = Math.round(box.h * q); target('bed', w, h, [1, 2], 3); target('live', w, h, [4]);
      clearTimeout(later); if (first) bake(56); else { bake(12); later = setTimeout(() => { bake(56); if (reduce) still(); else refit(); }, 180); }      // rough while the window is being dragged, then properly
    }
    const ly = project([0, 0, wide ? -1.34 : -1.30])[1]; for (const it of ITEMS) { const k = project([it.x, KNOB, 0]); it.sx = k[0]; it.sy = k[1]; it.lx = cx + (it.x / (3 * PITCH)) * Math.max(s * (wide ? .86 : 1.02), 92); it.ly = ly; it.el.style.left = it.lx + 'px'; it.el.style.top = ly + 'px'; const a = Math.atan2(k[1] - ly, k[0] - it.lx), r = Math.max(9, s * .085); it.line = [it.lx, ly + 20, k[0] - Math.cos(a) * r, k[1] - Math.sin(a) * r]; }
    const w = Math.min(s * 1.7, W * .62); card.box = { left: cx - w / 2, top: H * .5 - w * .42, width: w, height: w }; if (!wide) card.box.left = (W - w) / 2; Object.assign(card.style, { left: card.box.left + 'px', top: card.box.top + 'px', width: w + 'px', height: w + 'px' });
  }

  // ---------- the robot ----------
  const HOVER = .62, REACH = LEN - (KNOB - TOP), MOST = L2 + L3 - .035, FACING = -Math.PI / 2;      // FACING: the middle of its first axis' travel, away from you, so it never has to go round the long way
  const hand = { p: V(0, 3, 0), v: V(0, 0, 0), a: 0, va: 0, b: 0, vb: 0, g: 0, vg: 0, jaw: .4, vj: 0, k: 120, off: V(0, 0, 0), wet: 0, in: false }, aim = { p: V(0, 1, 0), q: V(0, 1, 0), g: 0, jaw: .4, mode: '', off: V(0, 0, 0), vel: V(0, 0, 0) };
  let base = V(2.16, DECK, 2.07);
  const tilt = (a, b) => norm(V(Math.sin(a), Math.cos(a) * Math.cos(b), Math.sin(b))), wrap = (a, mid, turn = TAU) => a - turn * Math.round((a - mid) / turn);
  const polar = p => { const x = p[0] - base[0], z = p[2] - base[2]; return [Math.hypot(x, z), wrap(Math.atan2(z, x), FACING)]; }, spin = (r, th, y) => V(base[0] + r * Math.cos(th), y, base[2] + r * Math.sin(th));
  // Which angle each axis needs, for the tool to be at p with `u` pointing back up the tool and the fingers opening along g
  function solve(p, u, g) {
    const wc = add(p, u, L6), [r, q1] = polar(wc), h = r - A1, v = wc[1] - DECK - RISE, d = clamp(Math.hypot(h, v), .5, L2 + L3 - .002), lift = Math.atan2(v, h);
    const a = lift + Math.acos(clamp((L2 * L2 + d * d - L3 * L3) / (2 * L2 * d), -1, 1)), b = Math.atan2(d * Math.sin(lift) - L2 * Math.sin(a), d * Math.cos(lift) - L2 * Math.cos(a)) - PHI;
    const e = V(Math.cos(q1), 0, Math.sin(q1)), side = V(-e[2], 0, e[0]), f = V(e[0] * Math.cos(b), Math.sin(b), e[2] * Math.cos(b)), n = V(-e[0] * Math.sin(b), Math.cos(b), -e[2] * Math.sin(b)), t = V(-u[0], -u[1], -u[2]);
    const c = cross(t, f), m = len(c), ax = norm(add(c, side, Math.max(0, .22 - m))), q4 = Math.atan2(dot(ax, n), dot(ax, side)), q5 = -Math.atan2(m, dot(f, t));      // in line with the forearm the wrist could roll any way it likes: there it's told to stay level
    const q6 = Math.atan2(dot(g, cross(t, ax)), dot(g, ax)); return [q1, a, b, q4, q5, q6];
  }
  // and the other way: where every part is, given the six angles
  function pose6([q1, a, b, q4, q5, q6]) {
    const e = V(Math.cos(q1), 0, Math.sin(q1)), side = V(-e[2], 0, e[0]), up = k => V(e[0] * Math.cos(k), Math.sin(k), e[2] * Math.cos(k)), l = up(a), f = up(b), n = up(b + Math.PI / 2);
    const S = add(add(base, e, A1), Y, RISE), E = add(S, l, L2), O = add(E, n, A3), wc = add(O, f, L4), ax = add(side.map(x => x * Math.cos(q4)), n, Math.sin(q4)), t = add(f.map(x => x * Math.cos(q5)), cross(ax, f), Math.sin(q5)), g = add(ax.map(x => x * Math.cos(q6)), cross(t, ax), Math.sin(q6));
    return { e, side, l, f, n, S, E, O, wc, ax, t, g, tcp: add(wc, t, L6) };
  }
  // the nearest place to p that it can get to. The limit is a soft one: it slows into it
  const cap = (x, m, w = .14) => x < m - w ? x : x > m + w ? m : x - (x - m + w) ** 2 / (4 * w);
  function within(p) {
    const [r, th] = polar(p), v = clamp(p[1] + L6 - DECK - RISE, -2.2, MOST * .92), most = A1 + Math.sqrt(MOST * MOST - v * v), y = Math.max(v - L6 + DECK + RISE, Math.hypot(p[0], p[2]) > POOL - .1 ? DECK + .06 : -9); return spin(-cap(-cap(r, most), -.95, .15), clamp(th, FACING - 2.1, FACING + 2.5), y);
  }
  // Whenever it's given something new to do, its target jumps. The jump is never passed on: it's carried as an offset that melts away, so every change of mind is one smooth curve.
  function steer(mode, p, dt, was) {
    if (mode !== aim.mode) { aim.mode = mode; aim.off = sub(was, p); aim.vel = V(0, 0, 0); }
    const w = mode === 'idle' || mode === 'word' ? 5 : 11, e = Math.exp(-w * dt); for (let i = 0; i < 3; i++) { const x = aim.off[i], v = aim.vel[i], c = v + w * x; aim.off[i] = (x + c * dt) * e; aim.vel[i] = (v - w * c * dt) * e; } aim.p = add(p, aim.off);
  }
  const mouse = { x: 0, y: 0, in: false, down: false, touch: false, ox: 0, oy: 0, quiet: 0, q: null };
  let T = 0, held = null, show = null, script = null, queue = null, rest = 3.4, power = 0, room = 0, lamp = 0, charge = 0, flash = 0, burst = 0, dim = 0, lift = 0;
  const run = (steps, more) => { script = { steps, i: 0, t: 0, p: aim.p.slice(), ...more }; };
  function follow(dt) {                                        // a list of moves, played one after another
    const s = script.steps[script.i]; script.t += dt; const t = clamp(script.t / s.d, 0, 1); if (s.path) aim.p = s.path(script.p, t); else if (s.to) aim.p = mix(script.p, s.to(), smooth(t)); if (s.jaw !== undefined) aim.jaw = s.jaw;
    aim.g = s.g ? s.g() : 0;
    if (script.t >= s.d || s.until && s.until()) { const mine = script; script.i++; script.t = 0; script.p = aim.p.slice(); if (s.end) s.end(); if (script === mine && script.i >= script.steps.length) { script = null; if (queue && !held && !demon.part) { const q = queue; queue = null; fetch(q); } } }
  }
  const above = it => V(it.x, KNOB + it.out, 0), clear = LEN + .28;
  function reach(x, y, z = 0, low = -9) {                      // the point the gripper goes to for a point on the screen: upright in front of the core, or flat over the water nearer you
    const d = ray(x, y); let t = (z - eye[2]) / d[2], p = add(eye, d, t); if (p[1] < low) { t = (low - eye[1]) / d[1]; p = add(eye, d, t); p[2] = Math.min(p[2], 2.6); } return p;
  }
  const onto = (x, y, h = 0) => { const d = ray(x, y); return add(eye, d, (h - eye[1]) / d[1]); };      // the point at this height that is under a point on the screen
  function take(it) { held = it; it.grip = 0; it.out = Math.max(it.out, .07 * it.hover); it.hover = 0; it.v = Math.max(0, it.v); }
  function drop() { held = null; demon.part = null; }
  // over and down in one curve, the way it moves best: turning about its base while it reaches
  const swoop = to => (a, t) => { const b = to(), side = Math.hypot(b[0] - a[0], b[2] - a[2]), k = ease(t / .86), y = ease((t - .10) / .90), [r0, t0] = polar(a), [r1, t1] = polar(b); return spin(lerp(r0, r1, k), lerp(t0, t1, k), lerp(a[1], b[1], y) + Math.min(.45, side * .28) * Math.sin(Math.PI * t) * (1 - y)); };
  function fetch(it) {                                         // the robot does the whole thing by itself
    if (script && script.idle) { script = null; drop(); }
    if (script) { if (script.stow || script.chore) queue = it; return; } if (show) { if (show.dir < 0) queue = it; return; } if (held && held !== it) return;
    if (it.page) load(it.page); const got = held === it && it.grip > 0, far = len(sub(hand.p, above(it)));
    run([...got ? [] : [{ path: swoop(() => above(it)), d: clamp(.24 + far * .10, .28, .52), jaw: 1, end: () => take(it) }], { to: () => above(it), d: got ? .1 : .4, until: () => it.grip >= 1 },
      { to: () => V(it.x, KNOB + REACH + .85, 0), d: .48, jaw: 0 }, { d: .6, jaw: 0, until: () => it.free }, { to: () => V(it.x * .6, clear - .1, .1), d: .13, jaw: 0, end: () => present(it) }]);
  }

  // ---------- held up to you ----------
  function present(it) {
    if (it.went) { it.went = false; mouse.down = false; stow(it); return; }      // already open in its own tab: just put it back
    show = { it, k: 0, dir: 0, t: 0 }; script = null; mouse.down = false; if (!it.page) { show.box = card.box; show.dir = 1; return; }
    whenReady(it.page, () => { if (!show || show.it !== it) return; show.box = paperBox(it.page); show.dir = 1; });
  }
  function stow(it) {                                          // back over its place in the core and down it goes
    show = null;
    run([{ to: () => V(it.x, KNOB + REACH + .10, 0), d: .42, jaw: 0 }, { d: .8, jaw: 0, until: () => swing(it) < .035 && len(it.w) < .25 && Math.abs(hand.p[0] - it.x) < .02, end: () => { it.th = Math.atan2(-it.d[0], -it.d[1]); it.vth = 0; it.out = hand.p[1] - KNOB; it.v = hand.v[1]; it.grip = 1; it.free = false; it.stow = true; hand.off = sub(hand.p, knobOf(it)); } },
      { to: () => V(it.x, KNOB, 0), d: .46, jaw: 0 }, { d: .4, jaw: 0, until: () => it.out < .012 }, { d: .07, jaw: 1, end: () => { it.stow = false; it.vth = .25; kick(it.x, 0, 2.2, .3); drop(); for (let i = 0; i < 14; i++) fizz(V(it.x + rand(-.09, .09), TOP + rand(-.1, .1), rand(-.09, .09)), rand(.006, .018)); } },
      { to: () => V(it.x + .1, .55, 0), d: .42, jaw: .6, end: () => { rest = 3; if (queue) { const q = queue; queue = null; script = null; fetch(q); } } }], { stow: true });
  }

  // ---------- left alone, it waits over the water ----------
  const home = () => wide ? V(.95, .62, -.95) : V(.98, .62, .50), park = () => spin(1.35, FACING - (wide ? .8 : .4), 1.25);
  function idle(dt, was) {                                     // turned a little your way if you're about
    const h = T < 1.75 ? park() : home(), g = mouse.in && mouse.quiet < 6 ? onto(mouse.x, mouse.y, .4) : null; rest -= dt; aim.jaw = .32; aim.g = 0; let p = V(h[0], h[1] + Math.sin(T * .8) * .012, h[2]);
    if (g) { const dx = g[0] - h[0], dz = g[2] - h[2], far = Math.hypot(dx, dz) || 1, k = .20 * smooth((5 - far) / 4); p = add(p, V(dx / far * k, 0, dz / far * k)); rest = Math.max(rest, 1); }
    steer('idle' + (T < 1.75 ? 0 : ''), p, dt, was); if (demon.lost > (demon.away ? 2 : 1.6) && !g && rest < 0) rescue();
  }

  // ---------- the water, every frame ----------
  const waves = texture(0, SEA.NT, SEA.NR, gl.RGBA16F, gl.RGBA, gl.FLOAT); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.REPEAT);
  function ripple(dt) {
    if (Math.random() < 40 * dt) { const a = rand(0, TAU), r = Math.sqrt(Math.random()) * .9; push(Math.cos(a) * r, Math.sin(a) * r, .11, rand(-.0011, .0011) * Math.min(3, power)); }      // the warm water coming up over the core
    SEA.step(dt, .0062); gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, waves); gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, SEA.NT, SEA.NR, gl.RGBA, gl.FLOAT, SEA.surf);
  }
  const onPool = p => Math.hypot(p[0], p[2]) < POOL;
  function stir(o, p, r, a) {                                  // something stands in the surface: the water it takes up has to go somewhere, so it makes a wake as it moves
    const w = o.wade || (o.wade = { p: null, a: 0 }), was = w.a; w.a += ((p ? a : 0) - w.a) * .22; if (Math.abs(w.a) < 1e-5) w.a = 0; const to = p || w.p;
    if (w.p && was) push(w.p[0], w.p[2], r, was); if (to && w.a && onPool(to)) push(to[0], to[2], r, -w.a); else w.a = 0; w.p = to && to.slice();
  }

  // ---------- drops in the air, bubbles in the water ----------
  let drops = [], bubbles = [], jets = [], damp = [];
  const drip = (p, r, v = V(0, 0, 0)) => { if (drops.length < 200 && p[1] > .01) drops.push({ p: p.slice(), v: v.slice(), r }); };
  const fizz = (p, r, steam) => { if (bubbles.length < 200 && p[1] < -.05) bubbles.push({ p: p.slice(), v: V(0, .1, 0), r, k: rand(0, 6), t: 0, steam }); };
  function splash(x, z, s) {                                   // s: how hard
    if (!onPool([x, 0, z])) return; sound.splash(s); push(x, z, .13, -.010 * Math.min(4, .6 + s)); if (s > .5) jets.push({ x, z, s, h: 0, t: 0 }); const n = clamp(3 + s * 8, 0, 34);
    for (let i = 0; i < n; i++) { const a = rand(0, 6.283), out = rand(.25, 1) * (.28 + .24 * s), y = rand(.5, 1) * (.75 + .72 * s); drip(V(x + Math.cos(a) * .07, .03, z + Math.sin(a) * .07), rand(.008, .021), V(Math.cos(a) * out, y, Math.sin(a) * out)); }
  }
  function boil(dt) {                                          // where the fuel is hot enough it makes steam
    for (let i = 0; i < LOT; i++) { const q = core.hot[i] * core.fuel[i]; if (Math.random() < (.018 + 2.4 * Math.max(0, q - 1.35)) * Math.min(1, q) * dt) { const [x, z] = ELEMENTS[i], a = rand(0, 6.283); fizz(V(x + Math.cos(a) * .08, TOP + rand(-.12, .02), z + Math.sin(a) * .08), rand(.007, .014 + .006 * Math.min(2, q)), true); } }
  }
  function fall(dt) {
    for (const j of jets) { j.t += dt; const h = depth(j.x, j.z), up = (h - j.h) / dt; if (j.t > .08 && h > .006 && up < .05 && j.up > 0) { j.gone = true; for (let i = 0, n = 1 + j.s * 1.6 | 0; i < n; i++) drip(V(j.x + rand(-.012, .012), .03 + i * .03, j.z + rand(-.012, .012)), rand(.013, .021) * (1 - i * .08), V(rand(-.07, .07), (1.1 + .34 * j.s) * (.62 + .38 * (i + 1) / n), rand(-.07, .07))); } else if (j.t > .8) j.gone = true; j.h = h; j.up = up; }      // the hole a splash leaves closes from all sides at once, and throws up a jet
    for (const d of drops) {
      d.v[1] -= 9.5 * dt; const k = 1 / (1 + .012 / d.r * len(d.v) * dt * .5); for (let i = 0; i < 3; i++) { d.v[i] *= k; d.p[i] += d.v[i] * dt; } const wet = onPool(d.p); if (d.p[1] > (wet ? 0 : DECK)) continue;      // small ones feel the air more
      d.gone = true; if (wet) push(d.p[0], d.p[2], .055, -d.r * .24 * clamp(-d.v[1] * .5, .3, 1.4)); else if (Math.hypot(d.p[0], d.p[2]) > POOL + .1) { damp.push({ p: V(d.p[0], DECK + .001, d.p[2]), r: d.r * rand(1.9, 2.7), a: 1 }); if (damp.length > 60) damp.shift(); }      // on the floor it leaves a wet spot, which dries
    }
    for (const b of bubbles) {                                 // buoyancy against drag; the big ones rise faster, and swerve
      b.t += dt; const [x, , z] = b.p, r0 = Math.hypot(x, z), warm = .34 * Math.min(2.5, core.mean) * Math.exp(-r0 * r0 * 1.1), end = .34 + b.r * 24, sw = b.r > .009 ? .9 * end * .35 : .03, f = 9 + 90 * b.r, u = V(Math.sin(b.k + b.t * f) * sw - x * warm * .35, end + warm, Math.cos(b.k + b.t * f) * sw - z * warm * .35); let hold = 9;
      for (const m of movers) { const dx = b.p[0] - m.p[0], dy = b.p[1] - m.p[1], dz = b.p[2] - m.p[2], s = clamp(dx * m.d[0] + dy * m.d[1] + dz * m.d[2], 0, m.l), d2 = (dx - m.d[0] * s) ** 2 + (dy - m.d[1] * s) ** 2 + (dz - m.d[2] * s) ** 2, k = Math.exp(-d2 / .022); if (k > .05) for (let i = 0; i < 3; i++) u[i] += m.v[i] * k * .8; }      // carried along by whatever goes by
      for (let i = 0; i < 3; i++) { b.v[i] += (u[i] - b.v[i]) * (1 - Math.exp(-hold * dt)); b.p[i] += b.v[i] * dt; }
      if (b.steam && b.p[1] > TOP + .15) { b.r -= .0070 * dt * (1 + b.t); if (b.r < .0025) b.gone = true; }      // steam meets cold water, and is gone before it gets to the top
      if (b.p[1] > -.01) { b.gone = true; push(b.p[0], b.p[2], .05, b.r * .16); if (b.r > .012) drip(V(b.p[0], .02, b.p[2]), b.r * .42, V(rand(-.1, .1), rand(.6, 1.1), rand(-.1, .1))); }
    }
    for (let i = 0; i < bubbles.length; i++) { const a = bubbles[i]; if (!a.gone) for (let j = i + 1; j < bubbles.length; j++) { const b = bubbles[j]; if (!b.gone && (a.p[0] - b.p[0]) ** 2 + (a.p[1] - b.p[1]) ** 2 + (a.p[2] - b.p[2]) ** 2 < (a.r + b.r) ** 2 && a.t > .1 && b.t > .1) { const m = a.r ** 3, n = b.r ** 3; a.p = mix(a.p, b.p, n / (m + n)); a.r = Math.min(.034, Math.cbrt(m + n)); a.steam = a.steam && b.steam; b.gone = true; } } }      // two that touch are one
    for (const d of damp) d.a -= dt / 14 * (.5 + d.r * 14);
    const live = o => !o.gone; drops = drops.filter(live); bubbles = bubbles.filter(live); jets = jets.filter(live); damp = damp.filter(d => d.a > 0);
  }
  let movers = [];                                             // the rods and the gripper, as far as they stir the water: where, which way they lie, how fast

  // ---------- the demon core ----------
  // Los Alamos, 1946. Two half-shells of beryllium round a ball of plutonium, with only a screwdriver keeping them apart. Closed, it goes critical.
  // Here it floats. `gap` is how far open the lid is, from 0 to 1; `part` is what the gripper has hold of; `hot` is the light it gives off.
  const berth = () => wide ? V(-1.32, 0, .98) : V(-.86, 0, 1.40), DEEP = .185, FRONT = .93;
  const demon = { p: berth(), v: V(0, 0, 0), up: V(0, 1, 0), w: V(0, 0, 0), front: .93, vf: 0, gap: 1, vg: 0, hot: .1, fear: 0, spent: false, jolt: 0, cool: 0, part: null, want: null, eyed: null, held: 0, wet: true, lost: 0, away: false, wade: null };
  const driver = { p: V(0, 0, 0), ax: V(1, 0, 0), off: V(0, 0, 0), out: false }, dry = p => Math.hypot(p[0], p[2]) > POOL - .02;
  const frameOf = d => { const f = V(Math.cos(d.front), 0, Math.sin(d.front)), x = norm(add(f, d.up, -dot(f, d.up))); return [x, d.up, cross(x, d.up)]; };
  const local = (l, d = demon) => { const [x, y] = frameOf(d); return add(add(d.p, x, l[0]), y, l[1]); };
  const seatAx = () => { const [x, y] = frameOf(demon); return norm(add(x.map(v => v * Math.cos(SLANT)), y, Math.sin(SLANT))); }, seat = () => local([RAD - .07 + STEM * Math.cos(SLANT), .02 + STEM * Math.sin(SLANT)]);      // where the screwdriver goes
  const knobAt = () => { const a = demon.gap * AJAR, c = Math.cos(a), q = Math.sin(a), y = RAD + .055; return local([-RAD + RAD * c - y * q, RAD * q + y * c]); };
  const across = a => Math.atan2(-a[0], a[2]);                 // how the fingers have to turn to close on something lying along a
  function level(p) { const r = .19, a = depth(p[0] - r, p[2]), b = depth(p[0] + r, p[2]), c = depth(p[0], p[2] - r), d = depth(p[0], p[2] + r); return [(b - a) / (2 * r), (d - c) / (2 * r), (a + b + c + d) / 4]; }      // felt across its whole width, so small ripples pass under it
  function shove(x, z, y, r, vx, vz) {                         // something solid at the surface pushes it aside
    if (demon.part || y > .32 || demon.p[1] > .4) return; const dx = demon.p[0] - x, dz = demon.p[2] - z, d = Math.hypot(dx, dz) || .01, R = r + RAD * .95; if (d > R) return;
    const nx = dx / d, nz = dz / d, into = (vx - demon.v[0]) * nx + (vz - demon.v[2]) * nz; demon.p[0] += nx * (R - d); demon.p[2] += nz * (R - d); if (into > 0) { demon.v[0] += nx * into; demon.v[2] += nz * into; demon.w = add(demon.w, V(nz, 0, -nx), into); if (into > .8) sound.knock(.35); }
  }
  function critical() {                                        // it shuts. A blue flash, and it's over: the heat itself puts it out
    const d = demon; d.spent = true; d.hot = 5.5; d.vg = 3.6; d.cool = 1.6; flash = 1; burst = 1; kick(d.p[0], d.p[2], 8, .9); sound.snap(); sound.boom();
    if (d.wet) { push(d.p[0], d.p[2], .34, .05); for (let i = 0; i < 26; i++) { const a = rand(0, 6.283); fizz(add(d.p, V(Math.cos(a) * rand(.1, .34), rand(-.5, -.2), Math.sin(a) * rand(.1, .34))), rand(.006, .017)); } for (let i = 0; i < 12; i++) { const a = rand(0, 6.283); drip(V(d.p[0] + Math.cos(a) * .27, .03, d.p[2] + Math.sin(a) * .27), rand(.008, .018), V(Math.cos(a) * .7, rand(1, 2.2), Math.sin(a) * .7)); } }
  }
  function lid(h) {                                            // what holds it open, and what happens when nothing does
    const d = demon, seated = d.part !== 'driver'; let hold = 1; d.jolt = Math.max(0, d.jolt - h); d.cool = Math.max(0, d.cool - h);
    if (seated) { if (!driver.out) { driver.p = seat(); driver.ax = seatAx(); } if (d.jolt) hold = 0; }
    else {
      driver.off = driver.off.map(v => v * Math.exp(-16 * h)); driver.p = add(hand.p, driver.off); driver.ax = norm(add(driver.ax, sub(seatAx(), driver.ax), 1 - Math.exp(-5 * h)));
      const rel = sub(driver.p, seat()), al = dot(rel, seatAx()), off = len(add(rel, seatAx(), -al)); if (al > .135 || off > .13) driver.out = true; else if (al < .10 && off < .07) driver.out = false;
      hold = driver.out ? 0 : 1 - .70 * smooth((Math.max(0, al) + off * .5) / .15); if (!driver.out && !d.away) { const l = len(rel) || 1, k = Math.min(.6, l * 6) / l; d.v[0] += rel[0] * k * h; d.v[2] += rel[2] * k * h; }      // the blade drags on the shell
    }
    if (hold) d.vg += ((hold - d.gap) * 420 - d.vg * 38) * h; else d.vg -= 26 * h;
    d.gap += d.vg * h; if (d.gap > 1.02) { d.gap = 1.02; d.vg = 0; } if (d.gap <= 0) { const hit = -d.vg; d.gap = 0; d.vg = 0; if (!d.spent) critical(); else if (hit > .8) { d.vg = hit * .22; sound.knock(.3 * Math.min(1, hit / 3)); } }
    if (d.spent && d.gap > .93 && hold && d.cool <= 0) d.spent = false;
    d.fear = d.spent ? d.fear * Math.exp(-9 * h) : clamp(1 - d.gap, 0, 1); if (d.spent) d.hot *= Math.exp(-2.7 * h); else d.hot += (.10 + 2.0 * d.fear ** 1.5 - d.hot) * (1 - Math.exp(-(d.hot > .3 && d.fear < .1 ? 4 : 16) * h));
  }
  function float(h) {
    const d = demon, r = Math.hypot(d.p[0], d.p[2]); let stand = Y, firm = 6, slow = 1.2;      // stand: which way up it wants to be, and how badly
    if (d.part === 'knob') {
      const goal = add(hand.p, sub(d.p, knobAt())), k = 1 - Math.exp(-(d.held = Math.min(60, d.held + 260 * h)) * h); d.v = mix(d.v, hand.v, k); d.p = mix(d.p, goal, k); firm = 60; slow = 9; stand = norm(V(-hand.v[0] * .05, 1, -hand.v[2] * .05)); d.wet = d.p[1] < .1 && !dry(d.p);
    } else {
      d.v[1] -= 9.5 * h; const pool = r < POOL - .02 && (d.p[1] < DECK + RAD * .4 || r < POOL - .2);
      if (pool) {
        const [gx, gz, y] = level(d.p), deep = clamp(y * 1.3 + RAD - d.p[1], 0, .42), in_ = clamp(deep / .08, 0, 1), was = d.wet; d.wet = deep > 0;
        if (d.wet && !was && d.v[1] < -.5) { const hit = -d.v[1]; splash(d.p[0], d.p[2], clamp(hit * .6, .3, 3)); push(d.p[0], d.p[2], .24, -.014 * Math.min(hit, 5)); if (hit > 3.2 && !d.cool) d.jolt = .32; for (let i = 0; i < hit * 3; i++) fizz(add(d.p, V(rand(-.15, .15), rand(-.5, -.28), rand(-.15, .15))), rand(.006, .016)); }
        const b = berth(), drag = d.part || d.eyed ? 5 : .9; d.v[1] = (d.v[1] + deep / DEEP * 9.5 * h) / (1 + (3.4 + 3 * Math.abs(d.v[1])) * in_ * h); d.v[0] += (-gx * 8 + (b[0] - d.p[0]) * .22 - d.v[0] * drag) * in_ * h; d.v[2] += (-gz * 8 + (b[2] - d.p[2]) * .22 - d.v[2] * drag) * in_ * h;
        stand = norm(V(-gx * 1.6, 1, -gz * 1.6)); firm = 30 * in_; slow = 1 + 3.2 * in_; d.vf += (wrap(FRONT - d.front, 0) * 2.2 - d.vf * 2.2) * in_ * h;
        const wall = POOL - RAD - .02; if (r > wall && d.p[1] < DECK + .1) { const nx = d.p[0] / r, nz = d.p[2] / r, out = d.v[0] * nx + d.v[2] * nz; d.p[0] = nx * wall; d.p[2] = nz * wall; if (out > 0) { d.v[0] -= nx * out * 1.4; d.v[2] -= nz * out * 1.4; if (out > .6) sound.knock(clamp(out * .2, .1, .5)); } }
        { const k = DIST / F, a = -cx * k + .55, b = (W - cx) * k - .35, off = d.p[0] < a ? a - d.p[0] : d.p[0] > b ? b - d.p[0] : 0; if (off) d.v[0] += (off * 14 - d.v[0] * 2) * in_ * h; }      // stays where you can see it
        d.lost = 0; d.away = false;
      } else {
        d.wet = false; const low = DECK + RAD;
        if (d.p[1] < low) { const hit = -d.v[1]; d.p[1] = low; d.v[1] = hit > .6 ? hit * .26 : 0; if (hit > .6) sound.knock(clamp(hit * .25, .1, .9)); if (hit > 2.2 && !d.cool) d.jolt = .32; const k = Math.exp(-(hit > .35 ? 9 : 4) * h); d.v[0] *= k; d.v[2] *= k; d.vf *= k; firm = 45; slow = 7; }
        { const x = d.p[0] - base[0], z = d.p[2] - base[2], m = Math.hypot(x, z) || .01, R = .39 + RAD; if (m < R && d.p[1] < DECK + .9) { const nx = x / m, nz = z / m, into = -(d.v[0] * nx + d.v[2] * nz); d.p[0] = base[0] + nx * R; d.p[2] = base[2] + nz * R; if (into > 0) { d.v[0] += nx * into * 1.3; d.v[2] += nz * into * 1.3; if (into > .6) sound.knock(clamp(into * .2, .1, .6)); } } }      // the robot's own foot
        const q = project(d.p); d.away = q[0] < -40 || q[0] > W + 40 || q[1] < -300 || q[1] > H + 50; if (d.p[1] < low + .02 && Math.hypot(d.v[0], d.v[2]) < .25 || d.away) d.lost += h; if (d.away && d.lost > 2) back2();
      }
      for (let i = 0; i < 3; i++) d.p[i] += d.v[i] * h;
    }
    const t = cross(d.up, stand); for (let i = 0; i < 3; i++) d.w[i] += (t[i] * firm - d.w[i] * slow) * h; d.up = norm(add(d.up, cross(d.w, d.up), h)); d.vf *= Math.exp(-.8 * h); d.front += d.vf * h; lid(h);
  }
  function back2() { const b = berth(); Object.assign(demon, { p: V(b[0], 5, b[2]), v: V(0, 0, 0), w: V(0, 0, 0), lost: 0, away: false, cool: 3 }); }      // thrown clean off the page: it drops back in from above
  const PINCH = -.22;                                          // the fingers, shut on something thinner than an element's knob
  function seize(what) { demon.want = null; demon.part = what; demon.held = 6; demon.lost = 0; if (what === 'driver') { driver.off = sub(driver.p, hand.p); driver.out = false; } sound.clink(); }
  const graspAt = what => what === 'driver' ? driver.p : knobAt(), graspG = what => what === 'driver' ? across(driver.ax) : 0;
  function rescue() {                                          // left lying on the floor: the robot goes and gets it
    const [r] = polar(demon.p); if (demon.away || r < 1 || r > 3.7) return back2(); const b = berth(), over = h => () => add(knobAt(), Y, h);
    run([{ path: swoop(over(.5)), d: 1.3, jaw: .8 }, { to: over(0), d: .55, jaw: .8 }, { d: .22, jaw: PINCH, end: () => seize('knob') }, { to: () => V(hand.p[0], 1.3, hand.p[2]), d: .7, jaw: PINCH }, { path: swoop(() => V(b[0], .42, b[2])), d: 1.5, jaw: PINCH }, { d: .35, jaw: PINCH, end: () => { demon.part = null; demon.v = V(0, 0, 0); } }, { d: .3, jaw: .8 }, { to: () => V(b[0], .95, b[2]), d: .5, jaw: .5, end: () => { rest = 2; } }], { idle: true, errand: true });
  }
  // the screwdriver goes back where it was: up to the gap, blade in, and the lid rides up on it
  const putBack = () => { const g = () => across(driver.ax), from_ = k => () => add(add(seat(), seatAx(), k), Y, k * .5), far = len(sub(hand.p, seat())); return [...far > .2 ? [{ path: swoop(from_(.26)), d: clamp(.35 + far * .16, .4, .9), jaw: PINCH, g }] : [], { to: from_(0), d: .34, jaw: PINCH, g }, { d: .5, jaw: PINCH, g, until: () => demon.gap > .9, end: () => { demon.part = null; driver.out = false; } }, { d: .14, jaw: .5, g }, { to: () => add(seat(), Y, .5), d: .34, jaw: .5, g, end: () => { rest = 2; } }]; };
  function stunt() {                                           // just a tap: it shows you. Takes the screwdriver, tries its luck, and slips
    const g = () => across(driver.ax), pull = k => () => add(seat(), seatAx(), k), got = demon.part === 'driver'; demon.want = null; if (demon.lost || demon.part === 'knob') { demon.part = null; return; }
    run([...got ? [] : [{ path: swoop(() => add(driver.p, Y, .22)), d: clamp(.3 + len(sub(hand.p, driver.p)) * .13, .35, .8), jaw: .5, g }, { to: () => driver.p, d: .22, jaw: .5, g }, { d: .16, jaw: PINCH, g, end: () => seize('driver') }],
      { to: pull(.085), d: .50, jaw: PINCH, g }, { to: pull(.045), d: .26, jaw: PINCH, g }, { to: pull(.118), d: .42, jaw: PINCH, g }, { to: () => add(pull(.42)(), Y, .34), d: .30, jaw: PINCH, g }, { d: .95, jaw: PINCH, g, end: () => { run(putBack(), { chore: true }); } }], { chore: true });
  }

  // ---------- the reactor: a chain reaction in every element ----------
  // Each has its own neutrons (`n`), some of which come a little late, from the ashes of earlier splits (`late`), and its own temperature (`hot`). Neutrons wander over to the
  // neighbours, and hot fuel catches fewer of them, which is what keeps it all steady. Four black control rods soak them up; they're on automatic, holding the power at 1.
  const LOT = ELEMENTS.length, core = { n: new Float64Array(LOT), late: new Float64Array(LOT), hot: new Float64Array(LOT), ash: new Float64Array(LOT), fuel: new Float64Array(LOT).fill(1), flow: new Float64Array(LOT), extra: new Float64Array(LOT), near: new Float64Array(LOT), lit: new Float32Array(LOT), mean: 0, last: 0, rate: 0, over: false };
  const PROMPT = 9, DELAY = .45, SPREADS = 6, COOLS = .85, link = [], pair = []; ELEMENTS.forEach(([x, z], i) => ELEMENTS.forEach(([X, Z], j) => { const d = Math.hypot(X - x, Z - z) / PITCH; if (j > i && d < 1.5) { link.push(i, j); pair.push(Math.exp(-d * d * .8)); } }));
  const RODS = CONTROL.map(([x, z], i) => ({ x, z, i, u: 0, v: 0, wait: 0, near: ELEMENTS.map(([X, Z]) => Math.exp(-((X - x) ** 2 + (Z - z) ** 2) / .13)) }));      // u: how far out
  let scram = 0, eject = 0;                                    // seconds left of each: shut down, and one rod fired right out
  const seen = n => n < 1 ? n : 1 + 1.55 * Math.log(n);        // to the eye, thirty times the light is not thirty times as bright
  function kick(x, z, a, r) { for (let i = 0; i < LOT; i++) core.n[i] += a * Math.exp(-((ELEMENTS[i][0] - x) ** 2 + (ELEMENTS[i][1] - z) ** 2) / (r * r)); }
  function react(h) {
    const c = core, { n, late, hot, ash, fuel, flow, extra, near } = c; let sum = 0, all = 0; for (let i = 0; i < LOT; i++) sum += n[i] * fuel[i]; c.mean = sum / LOT; const lm = Math.log(c.mean + 1e-4); c.rate = (lm - c.last) / h; c.last = lm; scram = Math.max(0, scram - h); eject = Math.max(0, eject - h);
    for (const r of RODS) {
      if (scram) { if ((r.wait -= h) <= 0 && r.u > 0) { r.v -= 5 * h; r.u += r.v * h; if (r.u <= 0) { r.u = 0; if (r.v < -.6) { sound.knock(.55); push(r.x, r.z, .12, .002); for (let i = 0; i < 4; i++) fizz(V(r.x + rand(-.06, .06), TOP + .08, r.z + rand(-.06, .06)), rand(.005, .012)); } r.v = 0; } } }
      else { r.wait = r.i * .05; const want = T < 1 ? 0 : charge > .02 ? .42 : clamp(-Math.log((c.mean + .002)) * .9 - c.rate * .35, -1, .55); r.v += (want - r.v) * (1 - Math.exp(-8 * h)); r.u = clamp(r.u + r.v * h, 0, 1); }
      all += r.u / 4;
    }
    const rho0 = 1.9 * (all - .5) + (eject ? 3 : 0); flow.fill(0); near.fill(0);
    for (let p = 0, q = 0; q < pair.length; p += 2, q++) { const i = link[p], j = link[p + 1], f = (n[j] - n[i]) * pair[q] * SPREADS; flow[i] += f; flow[j] -= f; near[i] += (1 - fuel[j]) * pair[q]; near[j] += (1 - fuel[i]) * pair[q]; }
    for (let i = 0; i < LOT; i++) {
      let rho = rho0 - .32 * (hot[i] - 1) + extra[i] - 1.6 * (1 - fuel[i]) - 1.7 * near[i]; for (const r of RODS) { const d = 1 - r.u / .3; if (d > 0) rho -= d * d * (1.25 + 7 * r.near[i]); }
      const f = PROMPT * (rho - 1), g = DELAY * late[i] + flow[i] + .004; n[i] = f < 0 ? (n[i] + g * h) / (1 - f * h) : Math.min(400, n[i] + (f * n[i] + g) * h); if (!(n[i] > 0)) n[i] = 0;      // the part that kills them goes in the divisor, so it can't overshoot
      late[i] += (PROMPT * n[i] * fuel[i] - DELAY * late[i]) * h; hot[i] += (n[i] * fuel[i] - hot[i]) * COOLS * h; ash[i] += (n[i] * fuel[i] - ash[i]) * .12 * h;
    }
    if (c.over ? c.mean < 3 : c.mean > 14) { c.over = !c.over; if (c.over) burstOut(); }
  }
  function glow() {                                            // what each gives off, and a small picture of it for the shaders
    let sum = 0; for (let i = 0; i < LOT; i++) sum += core.lit[i] = (seen(core.n[i]) + .05 * core.ash[i]) * core.fuel[i]; power = sum / LOT;
    for (let k = 0, o = 0; k < lamps.length; k++) { let v = 0; for (let j = 0; j < 7; j++, o++) v += core.lit[lampOf[o]] * lampBy[o]; lamps[k] = v + power * lampFar[k]; }
    gl.activeTexture(gl.TEXTURE7); gl.bindTexture(gl.TEXTURE_2D, lampTex); gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, 48, 48, gl.RED, gl.FLOAT, lamps);
  }
  const lamps = new Float32Array(48 * 48), lampFar = new Float32Array(48 * 48), lampOf = new Uint8Array(48 * 48 * 7), lampBy = new Float32Array(48 * 48 * 7), lampTex = texture(7, 48, 48, gl.R16F, gl.RED, gl.FLOAT);
  for (let k = 0; k < 48 * 48; k++) { const x = ((k % 48 + .5) / 48 - .5) * 2.6, z = (((k / 48 | 0) + .5) / 48 - .5) * 2.6, l = ELEMENTS.map(([X, Z], i) => [i, Math.exp(-((X - x) ** 2 + (Z - z) ** 2) / .0145)]).sort((a, b) => b[1] - a[1]).slice(0, 7), sum = l.reduce((a, b) => a + b[1], .012); lampFar[k] = .012 / sum; l.forEach(([i, w], j) => { lampOf[k * 7 + j] = i; lampBy[k * 7 + j] = w / sum; }); }
  // Hold down on the core and the rods come up; hold long enough and one is fired right out. It goes far past critical, and its own heat puts it out again: a real one is pulsed exactly like this.
  const onCore = (x, y) => { const p = onto(x, y, TOP); return Math.hypot(p[0], p[2]) < 1.18; };
  const onControl = (x, y) => RODS.some(r => {                 // one of the four control rods. They belong to the reactor: pressing one does nothing
    const a = project([r.x, TOP + .06 + .40 * r.u, r.z]), b = project([r.x, TOP - .06, r.z]), t = clamp((y - a[1]) / (b[1] - a[1] || 1), 0, 1); return Math.hypot(x - lerp(a[0], b[0], t), y - lerp(a[1], b[1], t)) < Math.max(mouse.touch ? 20 : 15, F * .012);
  });
  function boom() { charge = 0; eject = .5; for (const r of RODS) r.wait = .05 * r.i; }
  function burstOut() {
    flash = 1; eject = Math.min(eject, .12); if (!stop.down) scram = Math.max(scram, 1.1); push(0, 0, .62, .085); push(0, 0, .24, .03); sound.boom();
    for (let i = 0; i < 46; i++) { const a = rand(0, 6.283), r = Math.sqrt(Math.random()) * 1.05; fizz(V(Math.cos(a) * r, TOP + rand(-.1, .12), Math.sin(a) * r), rand(.006, .020)); }
    for (let i = 0; i < 16; i++) { const a = rand(0, 6.283), r = rand(.05, .5); drip(V(Math.cos(a) * r, .03, Math.sin(a) * r), rand(.008, .02), V(Math.cos(a) * .5, rand(1.2, 2.6), Math.sin(a) * .5)); }
  }

  // ---------- the big red button ----------
  // Scram: every control rod is let go and falls into the core. Most of the light goes at once; the last of it takes its time, because some of the neutrons come late.
  const button = $('#scram'), stop = { p: V(0, 0, 0), y: 0, v: 0, down: false, held: false };
  function press() {
    if (reduce) { stop.down = !stop.down; button.setAttribute('aria-pressed', stop.down); return still(); }
    if (stop.down) { stop.down = false; scram = Math.min(scram, .01); } else { stop.down = true; scram = 16; eject = 0; for (const r of RODS) { r.wait = .03 + r.i * .035; r.v = 0; } } sound.knock(.9); button.setAttribute('aria-pressed', stop.down);
  }
  button.addEventListener('click', press); button.addEventListener('pointerdown', () => { stop.held = true; }); addEventListener('pointerup', () => { stop.held = false; });

  // ---------- where the elements are ----------
  // In its slot an element can only slide, and lean a little, more the further it's out; `turnAt` is the lip it leans on. Free, it hangs from the gripper like a pendulum, in any direction.
  const turnAt = TOP - .12, armOf = it => KNOB + it.out + .07 * it.hover - turnAt;
  const axisOf = it => it.free ? it.d : V(-Math.sin(it.th), -Math.cos(it.th), 0), knobOf = it => it.free ? hand.p : V(it.x + Math.sin(it.th) * armOf(it), turnAt + Math.cos(it.th) * armOf(it), 0);
  const cut = (a, b) => a[1] > 0 && b[1] < 0 ? mix(a, b, a[1] / (a[1] - b[1])) : null, swing = it => Math.hypot(it.d[0], it.d[2]);
  function loosen(it) {                                        // the end clears the core
    const a = it.th, c = Math.cos(a), s = Math.sin(a); it.d = axisOf(it); it.w = V(-c * it.vth, s * it.vth, 0); it.free = true; it.tight = 0; it.hover = 0; kick(it.x, 0, .7, .28); sound.clunk(1); if (!it.stow) { const gap = len(sub(aim.p, hand.p)) + .01, v = len(hand.v); hand.k = clamp(((1.8 * v + Math.sqrt(3.24 * v * v + 32 * gap)) / (2 * gap)) ** 2, 30, 300); }      // just the pull that carries on at this speed and a little over: it comes away without a lurch
    for (let i = 0; i < 16; i++) fizz(V(it.x + rand(-.06, .06), rand(TOP - .3, TOP + .1), rand(-.06, .06)), rand(.007, .020));
  }

  // ---------- one small step: 1/240 s ----------
  function tick(h, to) {
    if (stop.down && !scram) { stop.down = false; button.setAttribute('aria-pressed', false); sound.knock(.4); } stop.v += (((stop.held ? -.062 : stop.down ? -.044 : 0) - stop.y) * 1500 - stop.v * 46) * h; stop.y += stop.v * h;
    float(h); if (T > .5) react(h);
    const it = held; let leanX = 0, leanZ = 0, stiff = 150, damp = 24;      // empty, the tool stays dead upright whatever the arm does
    if (it && !it.free && !it.grip && len(sub(hand.p, knobOf(it))) < .05) { it.grip = 1e-3; hand.off = sub(hand.p, knobOf(it)); sound.clink(); }      // it touches, and only then closes
    if (it && !it.free && it.grip) {
      it.grip = Math.min(1, it.grip + h * 10);
      const up = to[1] - KNOB; let turn = 0;
      if (it.stow) { it.v += ((up - it.out) * 420 - it.v * 41) * h; it.tight *= Math.exp(-9 * h); }
      else {
        // Your pull is a spring between hand and element. Friction in the slot holds it back: strongest at the start, less the further it's out, and never quite a dead stop,
        // so it creeps, gives and slides instead of jerking. (Friction goes into the divisor, which keeps it smooth however stiff it is.)
        const x = clamp(it.out / REACH, 0, 1), pull = it.grip < 1 ? 0 : up - it.out, hold = .035 + .17 * (1 - x) ** 1.4 + .10 * Math.exp(-it.out / .06);
        it.v = (it.v + h * 250 * 1.25 * Math.tanh(pull / 1.25)) / (1 + h * (21 + 250 * hold / (.13 + Math.abs(it.v)))); it.tight += (clamp(pull / .42, 0, 1) - it.tight) * (1 - Math.exp(-18 * h));
        const give = .010 + .19 * x * x; turn = clamp((to[0] - it.x) * .30, -give, give);
      }
      it.out += it.v * h; if (it.out < 0) { it.out = 0; it.v = Math.max(0, it.v); } it.vth += ((turn - it.th) * 190 - it.vth * 17) * h; it.th += it.vth * h;
      const k = knobOf(it), L = armOf(it), s = Math.sin(it.th), c = Math.cos(it.th);
      hand.off = hand.off.map(v => v * Math.exp(-20 * h)); hand.v = V(c * it.vth * L + s * it.v, c * it.v - s * it.vth * L, 0); hand.p = add(k, hand.off);
      leanX = it.th + clamp((to[0] - it.x) * .08, -.07, .07) * it.tight; stiff = 260; damp = 32;
      if (!it.stow && it.out >= REACH) loosen(it);
    } else {
      const goal = it && it.free ? 300 : aim.mode === 'idle' || aim.mode === 'idle0' ? 60 : aim.mode === 'word' ? 90 : 520; hand.k = goal < hand.k ? goal : hand.k + (goal - hand.k) * (1 - Math.exp(-5 * h)); const K = hand.k, D = 2 * Math.sqrt(K) * (it && it.free ? .9 : 1), [r, th] = polar(hand.p), [rt, tt] = polar(to), c = Math.cos(th), s = Math.sin(th), vr = hand.v[0] * c + hand.v[2] * s, vt = hand.v[2] * c - hand.v[0] * s;
      const er = rt - r, et = (tt - th) * r, ey = to[1] - hand.p[1], far = Math.hypot(er, et, ey), slew = Math.min(1, cap(far, 9.5 * D / K, .3) / (far || 1));      // it has a top speed, and cruises at it
      const ar = er * slew * K - vr * D - vt * vt / r, ath = et * slew * K - vt * D + 2 * vr * vt / r, ac = V(c * ar - s * ath, ey * slew * K - hand.v[1] * D, s * ar + c * ath); for (let i = 0; i < 3; i++) { hand.v[i] += ac[i] * h; hand.p[i] += hand.v[i] * h; }      // a spring in the arm's own terms, reach and turn, so it swings about its base and never cuts across it
      if (it && it.free) {
        stiff = 240; damp = 24;
        // A heavy rod hung from its end. Whatever the hand does, it lags, overtakes and settles. Under water it's lighter and the water holds it back.
        const L = LEN, tipY = hand.p[1] + it.d[1] * L, sunk = clamp(-tipY / Math.max(.2, hand.p[1] - tipY), 0, 1), g = V(-ac[0] * .85, -19 * (1 - .35 * sunk) - ac[1] * .85, -ac[2] * .85), gd = dot(g, it.d), vd = dot(hand.v, it.d), thick = 6.5 * sunk, thin = show || script && !script.idle ? 5 : .42;
        for (let i = 0; i < 3; i++) it.w[i] += ((g[i] - it.d[i] * gd) * 1.5 / L - (it.w[i] + (hand.v[i] - it.d[i] * vd) * 1.3 / L) * thick - it.w[i] * thin) * h;
        const w2 = dot(it.w, it.w); if (w2 > 90) it.w = it.w.map(v => v * Math.sqrt(90 / w2)); it.w = add(it.w, it.d, -dot(it.w, it.d)); it.d = norm(add(it.d, it.w, h));
        hand.v = add(hand.v, it.d, w2 * L * .10 * h);          // and it pulls back
        if (!show) for (const s of [.45, .7, 1]) {             // it can't go through the edge of the pool
          const p = add(hand.p, it.d, L * s), r = Math.hypot(p[0], p[2]), low = DECK + .10; if (p[1] > low || r < POOL - .08) continue;
          const inn = r - (POOL - .08), upw = low - p[1], n = inn < upw ? V(-p[0] / r, 0, -p[2] / r) : V(0, 1, 0), m = Math.min(inn, upw); it.d = norm(add(it.d, n, m / (L * s))); const into = dot(it.w, n); if (into < 0) { it.w = add(it.w, n, -into * 1.35); if (into < -.8) hand.v = add(hand.v, n, .25); }
        }
        leanX = Math.asin(clamp(-it.d[0], -.9, .9)) * .6; leanZ = Math.asin(clamp(-it.d[2], -.9, .9)) * .6;      // the wrist gives a little with the swing
      }
    }
    hand.va += ((leanX - hand.a) * stiff - hand.va * damp) * h; hand.a += hand.va * h; hand.vb += ((leanZ - hand.b) * stiff - hand.vb * damp) * h; hand.b += hand.vb * h; hand.vj += ((aim.jaw - hand.jaw) * 620 - hand.vj * 50) * h; hand.jaw += hand.vj * h;
    hand.vg += (wrap(aim.g - hand.g, 0, Math.PI) * 260 - hand.vg * 32) * h; hand.g += hand.vg * h;
    for (const o of ITEMS) {
      if (o === held || o.free) continue; o.tight *= Math.exp(-14 * h); o.grip = 0;
      if (o.out > 0 || o.v > 0) {                              // let go: it sinks back home and lands with a flash
        o.v = (o.v - 11 * h) / (1 + 2.6 * h); o.out += o.v * h;
        if (o.out <= 0) { const hit = -o.v; o.out = 0; o.v = hit > .8 ? hit * .16 : 0; if (hit > .5) { o.vth += rand(-.5, .5) * hit; kick(o.x, 0, hit * .7, .28); push(o.x, 0, .16, .003 * hit); sound.clunk(.5); for (let i = 0; i < hit * 5; i++) fizz(V(o.x + rand(-.08, .08), TOP + rand(-.1, .1), rand(-.08, .08)), rand(.006, .016)); } }
      }
      o.vth += (-o.th * 380 - o.vth * 9) * h; o.th += o.vth * h;
    }
  }

  // ---------- one frame ----------
  const hovered = it => !mouse.touch && it.el.matches(':hover');
  const gap = (it, x, y) => Math.hypot(x - it.sx, (y - it.sy) * (y > it.sy ? .85 : 1));
  const near = (x, y) => { let best = null, d = Math.max(30, F * .034); for (const it of ITEMS) { const q = gap(it, x, y); if (q < d) { d = q; best = it; } } return best; };
  const flag = (el, k, on) => { const m = el._on || (el._on = {}); if (m[k] !== on) { m[k] = on; el.classList.toggle(k, on); } };
  const lit = t => t < 1.7 ? 0 : t < 1.76 ? .5 : t < 1.88 ? .08 : lerp(.55, 1, smooth((t - 1.88) / .7));      // the lights in the hall: a blink, then on
  const inReach = (x, y) => { const p = onto(x, y, .1), here = Math.hypot(p[0], p[2]) < POOL + (mouse.at ? .42 : .22); return mouse.at = here || !!near(x, y) || ITEMS.some(hovered) || !!overDemon(x, y); };
  const overDemon = (x, y) => {                                // the screwdriver, or the thing itself
    if (demon.part) return null; const far = p => { const q = project(p); return Math.hypot(x - q[0], y - q[1]); }, k = demon.eyed ? 1.3 : 1, a = far(driver.p), b = far(demon.p); return a < Math.max(mouse.touch ? 32 : 24, F * .021) * k && a < b ? 'driver' : b < Math.max(mouse.touch ? 38 : 30, F * .029) * k ? 'knob' : null;
  };
  function frame(dt) {
    T += dt; mouse.quiet += dt; dim = Math.max(dim * Math.exp(-2.6 * dt), .88 * smooth(charge * 1.15), .84 * smooth(demon.fear * 1.25)); burst *= Math.exp(-5.5 * dt); if (T > 3 && Math.random() < (demon.part || demon.fear > .02 ? 4 + 130 * demon.fear ** 2 : 0) * dt) sound.tick(); room = lit(T) * (1 - dim); lamp += ((T < .95 ? 0 : lerp(1, .80, room)) - lamp) * (1 - Math.exp(-14 * dt)); flag(root, 'dark', room < .5);
    if (from && from.core && T - from.t > .4 && mouse.down && !script && !show) {      // a real hold, never just a click
       charge += dt / 1.15; push(rand(-.7, .7), rand(-.7, .7), .07, rand(-.008, .008) * charge); if (Math.random() < charge * 40 * dt) { const a = rand(0, 6.283), r = rand(0, 1); fizz(V(Math.cos(a) * r, TOP + .05, Math.sin(a) * r), rand(.005, .013)); } if (charge >= 1) { from.core = false; boom(); } } else charge *= Math.exp(-6 * dt);
    flash *= Math.exp(-4.2 * dt); const pullOn = held && !held.free && !held.stow ? held.tight : 0, spotAt = mouse.in && !show && onCore(mouse.x, mouse.y) ? onto(mouse.x, mouse.y, TOP) : null;
    for (let i = 0; i < LOT; i++) { const [x, z] = ELEMENTS[i], near = spotAt ? Math.exp(-((x - spotAt[0]) ** 2 + (z - spotAt[2]) ** 2) / .055) : 0; core.extra[i] += (near * (.75 + 1.5 * charge) + pullOn * .5 * Math.exp(-((x - (held ? held.x : 0)) ** 2 + z * z) / .05) - core.extra[i]) * (1 - Math.exp(-9 * dt)); if (T > .5 && T < 1.4) { const k = smooth((T - .5 - Math.hypot(x, z) * .55) / .22) * (1 - Math.exp(-30 * dt)); core.n[i] += (1.5 - .5 * smooth((T - .8) / .5) - core.n[i]) * k; core.late[i] += (PROMPT / DELAY - core.late[i]) * k; core.hot[i] += (1 - core.hot[i]) * k; core.ash[i] += (1 - core.ash[i]) * k; } }      // it lights from the middle outward; and it answers to your hand, and to the strain on a rod
    if (T >= .5 && T < 1) for (const r of RODS) r.u += (.5 - r.u) * (1 - Math.exp(-6 * dt));
    const over = !held && !show && !script && mouse.in ? near(mouse.x, mouse.y) : null, focus = ITEMS.find(it => it.el === document.activeElement && it.el.matches(':focus-visible')), was = aim.p.slice(); let word = null;
    const here = held || demon.part || demon.want || mouse.in && inReach(mouse.x, mouse.y); word = here && !held && !demon.part && !mouse.touch ? ITEMS.find(hovered) : null;
    flag(root, 'claw', !!here && !mouse.touch && !word && (!!held || !!demon.part || len(sub(hand.p, aim.q)) < ((root._on || {}).claw ? .8 : .4)) && len(sub(aim.q, within(aim.q))) < .16);      // the pointer goes when the gripper is where it is, and comes back where the arm can't follow
    for (const o of ITEMS) { const R = Math.max(32, F * .031), w = script || held || show ? 0 : o === focus && !here ? 1 : o !== over ? 0 : from && from.it === o && mouse.down ? 1 : smooth((R - gap(o, mouse.x, mouse.y)) / (R * .6)); o.mag += (w - o.mag) * (1 - Math.exp(-(w > o.mag ? 5.5 : 9) * dt)); }      // how firmly each rod draws the claw down: nothing until you're right by it
    if (!here || held || script) demon.eyed = null; lift += (smooth(charge * 1.8) - lift) * (1 - Math.exp(-(charge > .01 ? 7 : 2.6) * dt));      // up out of the way while it builds, and back in its own time
    if (script) { follow(dt); if (held && !held.free && !held.stow) aim.jaw = held.grip ? 0 : 1; }
    else if (show) aim.jaw = 0;
    else if (here) {
      if ((held && held.free || demon.part === 'knob') && mouse.touch) mouse.oy += (-90 - mouse.oy) * (1 - Math.exp(-5 * dt));   // clear of your finger
      const pull = over ? over.mag : 0, toy = !over && !word && !held && !demon.part ? demon.want || overDemon(mouse.x, mouse.y) : null, wade = mouse.down && from && from.water; rest = 2.5; demon.eyed = toy; aim.jaw = lerp(.40, .95, pull); aim.g = 0; let p, mode;
      if (held && !held.free && held.grip < 1) { mode = 'take'; p = knobOf(held); aim.jaw = held.grip ? 0 : .95; }
      else if (held) { mode = held.free ? 'free' : 'pull'; aim.jaw = 0; const x = clamp(mouse.x + mouse.ox, 16, W - 16), y = Math.max(12, mouse.y + mouse.oy); p = reach(x, y); if (held.free) { const low = lerp(TOP + LEN + .10, clear + .05, smooth((Math.abs(p[0]) - 1.5) / .8)); if (p[1] < low) p = onto(x, y, low); } }      // high enough for the rod to clear whatever is under it, and still where you're pointing
      else if (demon.part === 'knob') { mode = 'carry'; aim.jaw = PINCH; p = reach(clamp(mouse.x, 16, W - 16), clamp(mouse.y + mouse.oy, 12, H - 12), 0, .62); }
      else if (demon.part) { mode = 'draw'; aim.jaw = PINCH; aim.g = across(driver.ax); const x = mouse.x + mouse.ox, y = mouse.y + mouse.oy, d = Math.hypot(mouse.x - from.x, mouse.y - from.y) * DIST / F; p = onto(x, y, from.h + clamp(d - .30, 0, 1.1) * .85); if (!driver.out) { p = add(seat(), sub(p, seat()), .40); mode = 'tease'; } }      // it's wedged in, and only comes a little at a time; then it lifts away
      else if (demon.want) { mode = 'catch'; aim.jaw = .55; aim.g = graspG(demon.want); p = graspAt(demon.want); if (len(sub(hand.p, p)) < .06) { const q = project(p); seize(demon.want); if (from) { from.x = mouse.x; from.y = mouse.y; from.h = p[1]; } mouse.ox = q[0] - mouse.x; mouse.oy = q[1] - mouse.y; } }
      else if (toy) { mode = 'toy' + toy; aim.jaw = .55; aim.g = graspG(toy); p = add(graspAt(toy), Y, toy === 'driver' ? .20 : .16); }
      else if (wade) { mode = 'wade'; aim.jaw = -.1; p = onto(mouse.x, mouse.y, -.02); if (!onPool(p)) p = reach(mouse.x, mouse.y, 0, HOVER); }
      else { mode = word ? 'word' : 'over'; p = word ? V(word.x, HOVER, .05) : reach(mouse.x, mouse.y, 0, HOVER); for (const o of ITEMS) if (o.mag > .002) p = mix(p, V(o.x, KNOB + .03 + .07 * o.hover, 0), o.mag); p = mix(p, home(), lift); }
      steer(mode, p, dt, was);
    } else if (focus) { steer('key' + focus.k, V(focus.x, lerp(.4, KNOB + .06, focus.mag), 0), dt, was); aim.jaw = 1; } else idle(dt, was); if (script || show) aim.mode = ''; aim.q = aim.p; aim.p = within(aim.p);

    const J = pose6(solve(hand.p, tilt(hand.a, hand.b), V(1, 0, 0))), bones = [[J.S, J.E, .22], [J.E, J.wc, .16], [J.wc, J.tcp, .14]].map(([a, b, r]) => [project(a), project(b), r * F / DIST]);
    const behind = o => bones.some(([a, b, r]) => { const w = o.el.offsetWidth / 2 - 14; for (const x of [-w, 0, w]) { const dx = b[0] - a[0], dy = b[1] - a[1], t = clamp(((o.lx + x - a[0]) * dx + (o.ly - a[1]) * dy) / (dx * dx + dy * dy + 1), 0, 1); if (Math.hypot(a[0] + dx * t - o.lx - x, a[1] + dy * t - o.ly) < r + 9) return true; } return false; });      // a name the arm is passing under gets an outline
    for (const o of ITEMS) {
      const lit = o === over && o.mag > .4 || o === focus || hovered(o); o.hover += ((lit && !held && !o.out ? 1 : 0) - o.hover) * (1 - Math.exp(-14 * dt)); flag(o.el, 'near', o === over); flag(o.el, 'up', o === held || !!show && show.it === o || o.out > .05);
      flag(o.el, 'over', !show && behind(o)); o.ink += ((o === held || o.out > .05 || held || show ? 0 : .55) - o.ink) * (1 - Math.exp(-14 * dt));
    }
    flag(root, 'holding', !!held && !(script && script.idle) || !!show);
    const n = Math.max(1, Math.round(dt * 240)); for (let i = 1; i <= n; i++) tick(dt / n, mix(was, aim.p, i / n));

    // up to you, or back
    if (show) {
      const s = show; s.t += dt; s.k = clamp(s.k + s.dir * dt / (s.dir > 0 ? .80 : .65), 0, 1); const el = s.it.page ? s.it.page.frame : card;
      if (s.box) unroll(el, s.box, s.k >= 1 ? 1 : smooth((s.k - .50) / .50));
      if (s.dir > 0 && s.k >= 1) { if (s.it.page) { if (!open) showPage(s.it.page); s.up = (s.up || 0) + dt; } else if (!s.done) { s.done = true; s.t = 0; } else if (s.t > .25 && s.dir > 0 && open !== LINKED) { if (visit(s.it)) s.dir = -1; else ask(); } }
      if (s.dir < 0 && s.k <= 0) stow(s.it); else if (s.it.page && !s.dir && s.t > 6) { s.t = -1e9; location.href = s.it.el.href; }   // the page never loaded: go to it instead
    }
    const away = show && show.k > .05;

    // what all that does to the water
    const dips = !away && hand.p[1] < .02 && onPool(hand.p); if (dips !== !!hand.in) { if (Math.abs(hand.v[1]) > 1.2) { splash(hand.p[0], hand.p[2], Math.abs(hand.v[1]) * .10); if (dips) for (let i = 0; i < 9; i++) fizz(add(hand.p, V(rand(-.15, .15), rand(-.25, -.1), rand(-.12, .12))), rand(.007, .018)); } hand.in = dips; }
    stir(hand, dips ? hand.p : null, .11, .012); if (!away && !demon.want && !demon.eyed && !script) shove(hand.p[0], hand.p[2], hand.p[1], .12, hand.v[0], hand.v[2]); stir(demon, demon.wet ? V(demon.p[0], 0, demon.p[2]) : null, .22, .012);
    if (dips) hand.wet = 1; else { hand.wet = Math.max(0, hand.wet - dt * .8); if (!away && Math.random() < hand.wet ** 2 * 14 * dt) drip(add(hand.p, V(rand(-.10, .10), -.05, rand(-.04, .04))), rand(.008, .014), hand.v.map(v => v * .5)); }
    for (const o of ITEMS) {
      const k = knobOf(o), ax = axisOf(o), tip = add(k, ax, LEN), gone = away && show.it === o, q = gone ? null : cut(k, tip), tv = o.free ? add(hand.v, o.w, LEN) : V(0, o.v, 0), s = len(tv); stir(o, q, .095, .020);
      if (q) shove(q[0], q[2], 0, .07, o.free ? hand.v[0] : 0, o.free ? hand.v[2] : 0);
      if (q) push(q[0], q[2], .085, clamp(tv[1], -3, 3) * .055 * dt);   // drags some water up with it
      const low = tip[1] < 0; if (o.low !== undefined && low !== o.low && !gone) { splash(tip[0], tip[2], clamp(s * .55, .4, 3.2)); if (low) for (let i = 0; i < 12; i++) fizz(add(tip, V(rand(-.08, .08), rand(-.25, -.06), rand(-.08, .08))), rand(.007, .02)); } o.low = low;
      if (k[1] < 0) o.wet = 1; else if (!q) { o.wet = Math.max(0, o.wet - dt * .22); if (!gone && Math.random() < o.wet ** 3 * 46 * dt) { const u = Math.random() < .55 ? 1 : rand(.3, 1); drip(add(k, ax, LEN * u), rand(.010, .020), o.free ? add(hand.v, o.w, LEN * u).map(v => v * .8) : undefined); } }
      if (!o.free && Math.abs(o.v) > .15 && Math.random() < Math.abs(o.v) * 26 * dt) fizz(V(o.x + rand(-.07, .07), TOP + rand(-.25, .02), rand(-.07, .07)), rand(.005, .015));      // bubbles out of the slot as it slides
    }
    for (const o of ITEMS) { core.fuel[o.slot] = clamp(1 - o.out / 1.3, 0, 1) * (o.free ? 0 : 1); const out = o.out > .5 || o.free; o.glow += ((out ? .8 : Math.min(1.4, core.lit[o.slot])) - o.glow) * (1 - Math.exp(-(out ? .8 : 12) * dt)); }
    glow(); movers = []; for (const o of ITEMS) if (o.out > .05 || o.free) { const v = o.free ? add(hand.v, o.w, LEN * .6) : V(0, o.v, 0); if (len(v) > .1) movers.push({ p: knobOf(o), d: axisOf(o), l: LEN, v }); } if (dips) movers.push({ p: hand.p, d: V(0, 1, 0), l: .3, v: hand.v });
    boil(dt); fall(dt); ripple(dt); sound.hum(Math.min(4, power), pullOn, charge, held && held.out / REACH || 0); draw();
  }

  // ---------- drawing ----------
  let on = null; const use = p => { on = p; gl.useProgram(p.p); };
  const set = (o) => { for (const k in o) { const l = on.u[k], v = o[k]; if (!l) continue; if (typeof v === 'number') gl.uniform1f(l, v); else if (v.length === 16) gl.uniformMatrix4fv(l, false, v); else if (v.length === 2) gl.uniform2fv(l, v); else if (v.length === 3) gl.uniform3fv(l, v); else gl.uniform4fv(l, v); } };
  function put(m, M) { gl.uniformMatrix4fv(on.u.uM, false, M); gl.vertexAttrib4f(5, 0, 0, 0, 0); gl.bindVertexArray(m.a); if (m.c) gl.drawElementsInstanced(gl.TRIANGLES, m.n, gl.UNSIGNED_INT, 0, m.c); else { gl.vertexAttrib3f(4, 0, 0, 0); gl.drawElements(gl.TRIANGLES, m.n, gl.UNSIGNED_INT, 0); } }
  function many(list, slow) {                                  // all drops, or all bubbles, in one go
    if (!list.length) return; list.forEach((d, i) => { SPRAY.data.set(d.p, i * 7); if (d.v) SPRAY.data.set(d.v, i * 7 + 3); else SPRAY.data.fill(0, i * 7 + 3, i * 7 + 6); SPRAY.data[i * 7 + 6] = d.r * (slow ? smooth(d.t * 6) : 1) + 1e-4; });
    gl.uniformMatrix4fv(on.u.uM, false, ONE); gl.bindVertexArray(SPRAY.a); gl.bindBuffer(gl.ARRAY_BUFFER, SPRAY.b); gl.bufferSubData(gl.ARRAY_BUFFER, 0, SPRAY.data.subarray(0, list.length * 7)); gl.drawElementsInstanced(gl.TRIANGLES, SPRAY.n, gl.UNSIGNED_INT, 0, list.length);
  }
  function pose() {                                            // where the robot and whatever it holds are, this instant
    const s = show, it = s && s.it, k = s && s.box ? ease(s.k / .64) : 0, now = solve(hand.p, tilt(hand.a, hand.b), V(Math.cos(hand.g), 0, Math.sin(hand.g))); if (!k) return { J: pose6(now), rod: null, k: 0 };
    // It turns to you and holds the rod up level, along the top of its page. Every axis starts and stops together; the wrist does the turning over.
    const b = s.box, side = V(-1, 0, 0), u = right, from_ = add(add(base, Y, RISE), V(0, 0, 0)); let d = F * LEN / (b.width * (it.page ? .94 : 1.1)), tip; for (; ; d += .12) { tip = add(add(eye, ray(b.left + b.width / 2, b.top - .067 * F / d + 4), d), side, -LEN / 2); if (d > 11 || len(sub(add(tip, u, L6), from_)) < MOST) break; }
    const to = solve(tip, u, upv), J = pose6(now.map((v, i) => lerp(v, i < 3 ? to[i] : wrap(to[i], v, i === 5 ? Math.PI : TAU), k)));
    return { J, rod: { it, k: J.tcp, ax: norm(mix(axisOf(it), J.t, smooth(s.k / .30))) }, k };
  }
  function parts(J) {                                          // the robot, piece by piece
    const { e, side, l, f, n, S, E, O, wc, ax, t, g, tcp } = J, u = V(-t[0], -t[1], -t[2]), gap = Math.max(.02, .062 + .095 * hand.jaw);
    const list = [[SHAPES.base, place(base, Y)], [SHAPES.turret, place(base, Y, e)], [SHAPES.upper, place(S, cross(side, l), l)], [SHAPES.elbow, place(E, n, f)], [SHAPES.tube, place(O, f, ax)], [SHAPES.wrist, place(wc, cross(ax, t), t)], [SHAPES.tool, place(tcp, u, g)], [SHAPES.finger, place(add(tcp, g, gap), u, g)], [SHAPES.finger, place(add(tcp, g, -gap), u, V(-g[0], -g[1], -g[2]))]];
    const caps = [[add(base, Y, .05), add(base, Y, .6), .25], [add(S, side, -.15), add(S, side, .15), .21], [S, E, .115], [add(E, side, -.13), add(E, side, .13), .165], [add(O, f, -.05), wc, .115], [wc, add(tcp, u, .2), .085], [add(tcp, u, .2), tcp, .05]];
    const lp = add(tcp, u, .178), q = project(tcp), tgt = onto(q[0], q[1] + F / DIST * .42, Math.min(TOP + .1, tcp[1] - 1)), ld = norm(add(norm(sub(tgt, lp)), u, -.9)); return { list, caps, lamp: lp, beam: ld };
  }
  function bake(steps) {                                       // everything that never moves
    const t = kept.bed; gl.bindFramebuffer(gl.FRAMEBUFFER, t.ms); lens(t); gl.clearColor(0, 0, 0, 1); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT); gl.enable(gl.DEPTH_TEST); gl.disable(gl.BLEND);
    use(bed); set(view()); set({ uRoom: 1, uSpot: [0, 0, 0, 0], uMark: 0, uSteps: steps, uWall: 0, uBend: 0, uHot: [0, 9, 0, 0] }); for (const s of ['core', 'reflector', 'holes', 'slots', 'lower', 'works']) put(SHAPES[s], ONE); set({ uWall: 1 }); put(SHAPES.tank, ONE); resolve(t, null, true);
  }
  const lens = t => gl.viewport(-box.x * t.w / box.w, -box.y * t.h / box.h, canvas.width * t.w / box.w, canvas.height * t.h / box.h);      // same view, cropped to the pool
  const view = () => ({ uEye: eye, uUp: upv, uBack: back, uCam: [cx, H - cy, F, dpr], uT: T, uVP: VP, uView: [2 * F / W, 2 * F / H] });
  function around(t, pts, pad) {                               // the part of a pool buffer that holds these points
    let a = 1e9, b = 1e9, c = -1e9, d = -1e9; for (const p of pts) { const q = project(p); a = Math.min(a, q[0]); b = Math.min(b, H - q[1]); c = Math.max(c, q[0]); d = Math.max(d, H - q[1]); }
    const kx = t.w / box.w, f = (v, o, m) => clamp(Math.round((v * dpr - o) * kx), 0, m); return [f(a - pad, box.x, t.w), f(b - pad, box.y, t.h), f(c + pad, box.x, t.w), f(d + pad, box.y, t.h)];
  }
  const join = (a, b) => !a ? b : !b ? a : [Math.min(a[0], b[0]), Math.min(a[1], b[1]), Math.max(a[2], b[2]), Math.max(a[3], b[3])];
  function layer(t, r, paint) {                                // redraw only the part that's in use, or was a moment ago
    const all = join(r, t.was); t.was = r; if (!all || all[2] <= all[0] || all[3] <= all[1]) return;
    gl.bindFramebuffer(gl.FRAMEBUFFER, t.ms); lens(t); gl.enable(gl.SCISSOR_TEST); gl.scissor(all[0], all[1], all[2] - all[0], all[3] - all[1]); gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT); if (r) { gl.scissor(r[0], r[1], Math.max(0, r[2] - r[0]), Math.max(0, r[3] - r[1])); paint(); } gl.disable(gl.SCISSOR_TEST); resolve(t, all);
  }
  const machine = list => { for (const [m, M] of list) { const k = PARTS.indexOf(m) + 1; set({ uSeam: k, uMark: k === 3 ? 4 : 0 }); put(m, M); } set({ uSeam: 0, uMark: 0 }); }, PARTS = [SHAPES.upper, SHAPES.elbow, SHAPES.tube, SHAPES.base];
  const CAPS = 16, capU = new Float32Array(CAPS * 8), rodU = new Float32Array(32);
  function draw() {
    const q = pose(), J = q.J, A = parts(J), { list, caps } = A, P = power, rods = [], mine = q.k > 0, s = F / DIST; let deep = [];
    rodU.fill(0); ITEMS.forEach((it, i) => {
      if (q.rod && q.rod.it === it) return; const k = knobOf(it), ax = axisOf(it), end = add(k, ax, LEN); rods.push([SHAPES.rods[i], place(k, V(-ax[0], -ax[1], -ax[2])), k[1] > -.2 || it.free ? it.wet : 0, k[1] > 0 || end[1] > 0, end[1] < 0, i + 1]);
      if (end[1] < 0) deep.push(k[1] > 0 ? cut(k, end) : k, end);
      let a = add(k, ax, .52), b = add(k, ax, 1.62); if (b[1] < 0) { if (a[1] > 0) a = mix(a, b, a[1] / (a[1] - b[1])); rodU.set([...a, clamp(it.out / .7, 0, 1) * clamp(len(sub(a, b)) * 1.6, 0, 1) * it.glow + it.hover * .14, ...b, 0], i * 8); }
      if (it.free) caps.unshift([k, end, .068]); else if (it.out && k[1] > .2) caps.unshift([k, cut(k, end) || k, .068]);
    });
    { const p = rackAt(0, 0, 0, 0, 0), y = RACK.y; rodU.set([p[12], y - .10, p[14], .30, p[12], y - .75, p[14], 0], 24); }
    const both = view(); both.uPower = P; both.uRod = rodU; both.uRoom = room; both.uSpot = [...A.lamp, mine ? 0 : lamp]; both.uAim = A.beam; both.uMark = 0; both.uHot = [...demon.p, demon.hot]; both.uFoot = [base[0], base[2], .38]; if (q.rod) caps.unshift([q.rod.k, add(q.rod.k, q.rod.ax, LEN), .068]);
    const d = demon, [dx, dy] = frameOf(d), ang = d.gap * AJAR, lx = add(dx.map(v => v * Math.cos(ang)), dy, Math.sin(ang)), ly = add(dy.map(v => v * Math.cos(ang)), dx, -Math.sin(ang)), toy = [[SHAPES.cup, place(d.p, dy, dx)], [SHAPES.pluto, place(d.p, dy, dx)], [SHAPES.lid, place(add(d.p, dx, -RAD), ly, lx)], [SHAPES.driver, place(driver.p, driver.ax, Math.abs(driver.ax[1]) > .9 ? X : Y)]];
    const swims = d.p[1] < RAD + .1 && !dry(d.p); caps.push([d.p, add(d.p, V(0, .02, 0)), RAD * .95], [driver.p, add(driver.p, driver.ax, -.2), .035], [add(stop.p, V(-.12, .02, 0)), add(stop.p, V(.12, .02, 0)), .225], [add(stop.p, V(0, .22, -.045)), add(stop.p, V(0, .221, -.045)), .13]); if (swims) deep.push(add(d.p, V(-.36, -.28, -.36)), add(d.p, V(.36, 0, .36))); if (driver.p[1] < .05) deep.push(add(driver.p, V(-.3, -.2, -.3)), add(driver.p, V(.3, 0, .3)));
    gl.disable(gl.BLEND); gl.enable(gl.DEPTH_TEST);

    gl.bindFramebuffer(gl.FRAMEBUFFER, WEBS); gl.viewport(0, 0, 512, 512); gl.clearColor(0, 0, 0, 1); gl.clear(gl.COLOR_BUFFER_BIT); use(net); set({ uThrow: 2.6 }); gl.disable(gl.DEPTH_TEST); gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE); gl.bindVertexArray(NETS.a); gl.drawElements(gl.TRIANGLES, NETS.n, gl.UNSIGNED_INT, 0); gl.disable(gl.BLEND); gl.enable(gl.DEPTH_TEST);

    // 1. what moves under water
    const dipped = !mine && J.tcp[1] < .10; if (dipped) for (const p of [J.tcp, J.wc, cut(J.O, J.wc) || J.wc]) if (p[1] < .15) deep.push(add(p, V(-.24, Math.min(-.05, -p[1]), .16)), add(p, V(.24, .05, -.16))); for (const b of bubbles) deep.push(b.p); for (const r of RODS) deep.push(V(r.x, TOP - .1, r.z), V(r.x, TOP + .48, r.z));
    layer(kept.live, deep.length ? around(kept.live, deep, 12 + s * .12) : null, () => {
      use(under); set(both); set({ uSteps: 9, uBend: 1, uWall: 0, uGas: 0 }); for (const r of rods) if (r[4]) { set({ uMark: r[5] }); put(r[0], r[1]); } set({ uMark: 0 }); for (const r of RODS) put(SHAPES.control, place(V(r.x, TOP + .06 + .40 * r.u, r.z), Y)); for (const [m, M] of toy) put(m, M); if (dipped) for (const [m, M] of list.slice(4)) put(m, M);
      if (bubbles.length) { set({ uGas: 1, uSteps: 4 }); gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); gl.depthMask(false); many(bubbles, true); gl.depthMask(true); gl.disable(gl.BLEND); }
    });

    // 2. shadows on the floor, the water, and what's above it
    gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.viewport(0, 0, canvas.width, canvas.height); gl.clearColor(0, 0, 0, 0); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    capU.fill(0); caps.slice(0, CAPS).forEach(([a, b, r], i) => capU.set([...a, r, ...b, 0], i * 8)); const n = Math.min(CAPS, caps.length);
    use(floor); gl.disable(gl.DEPTH_TEST); set(both); set({ uCap: capU, uFlat: 0, uFlash: flash, uSelf: 0 }); gl.uniform1i(on.u.uCaps, n);
    { const m = .45 * s * dpr; let r = [box.x - m, box.y - m, box.x + box.w + m, box.y + box.h + m]; for (const [a, b, w] of n ? caps.slice(0, CAPS) : []) for (const e of [a, b]) { const h = Math.max(0, e[1] - DECK), k = project([e[0] + .46 * h, DECK, e[2] + .26 * h]), z = (w + .03 + h * .06) * s * 1.3 * dpr, x = k[0] * dpr, y = (H - k[1]) * dpr; r = join(r, [x - z, y - z, x + z, y + z]); }
      { const k = project(base), z = .95 * s * dpr; r = join(r, [k[0] * dpr - z, (H - k[1]) * dpr - z, k[0] * dpr + z, (H - k[1]) * dpr + z]); }
      if (room < 1 || flash > .004 || d.hot > .3) r = [0, 0, canvas.width, canvas.height];
      r = r.map((v, i) => clamp(Math.round(v), 0, i % 2 ? canvas.height : canvas.width)); gl.enable(gl.SCISSOR_TEST); gl.scissor(r[0], r[1], r[2] - r[0], r[3] - r[1]); gl.bindVertexArray(EMPTY); gl.drawArrays(gl.TRIANGLES, 0, 3); gl.disable(gl.SCISSOR_TEST); gl.enable(gl.DEPTH_TEST); }      // only where there's a shadow to draw
    if (damp.length) { use(spot); set({ uVP: VP }); gl.disable(gl.DEPTH_TEST); gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); gl.bindVertexArray(EMPTY); for (const d of damp) { set({ uAt: [...d.p, d.r], uInkA: .34 * smooth(d.a * 1.6) * room }); gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4); } gl.disable(gl.BLEND); gl.enable(gl.DEPTH_TEST); }
    use(water); set(both); set({ uBox: [box.x, box.y, box.w, box.h] }); gl.bindVertexArray(DISC.a); gl.drawElements(gl.TRIANGLES, DISC.n, gl.UNSIGNED_INT, 0);
    if (!mine) { use(thread); gl.disable(gl.DEPTH_TEST); gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); gl.bindVertexArray(EMPTY); set({ uPx: [W * dpr, H * dpr], uThick: Math.max(.5, dpr * .5) }); for (const o of ITEMS) if (o.ink > .01) { set({ uAB: o.line.map(v => v * dpr), uInkA: o.ink }); gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4); } gl.disable(gl.BLEND); gl.enable(gl.DEPTH_TEST); }
    use(air); set(both); set({ uClip: 1, uBend: 0, uFilm: 0, uShade: 1, uSelf: 0, uDrop: 0, uCone: 0, uFade: [0, 0, 0, 0], uCap: capU }); gl.uniform1i(on.u.uCaps, n); put(SHAPES.rim, ONE); set({ uSelf: 1, uMark: 5 }); put(SHAPES.scram, place(stop.p, Y)); set({ uMark: 0 }); put(SHAPES.knob, place(add(stop.p, V(0, .155 + stop.y, -.045)), Y)); set({ uSelf: 0 }); set({ uSelf: 1 }); for (const r of rods) if (r[3]) { set({ uFilm: r[2], uMark: r[5] }); put(r[0], r[1]); } set({ uFilm: 0, uMark: 0 }); for (const [m, M] of toy) put(m, M);
    if (!mine) machine(list); if (drops.length) { set({ uDrop: 1 }); many(drops); set({ uDrop: 0 }); }
    if (!mine && lamp > .01) { set({ uCone: lamp * lerp(.16, .045, room) }); gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); gl.depthMask(false); put(SHAPES.cone, place(A.lamp, A.beam.map(v => -v))); gl.depthMask(true); gl.disable(gl.BLEND); set({ uCone: 0 }); }

    // 3. close up: everything else goes dark
    if (mine) {
      use(floor); gl.disable(gl.DEPTH_TEST); gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); set({ uFlat: .94 * q.k, uInk: [.035, .030, .022] }); gl.bindVertexArray(EMPTY); gl.drawArrays(gl.TRIANGLES, 0, 3); gl.disable(gl.BLEND); gl.enable(gl.DEPTH_TEST); gl.clear(gl.DEPTH_BUFFER_BIT);
      use(air); set({ uClip: 0, uFade: [...J.tcp, q.k], uFilm: q.rod.it.wet, uMark: ITEMS.indexOf(q.rod.it) + 1 }); put(SHAPES.rods[ITEMS.indexOf(q.rod.it)], place(q.rod.k, V(-q.rod.ax[0], -q.rod.ax[1], -q.rod.ax[2]), norm(mix(right, V(0, -upv[1], -upv[2]), q.k)))); set({ uFilm: 0, uMark: 0 }); machine(list);
    }
    if (burst > .01) { use(floor); gl.disable(gl.DEPTH_TEST); gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); set({ uFlat: Math.min(.86, 1.15 * burst), uInk: [.42, .80, 1] }); gl.bindVertexArray(EMPTY); gl.drawArrays(gl.TRIANGLES, 0, 3); gl.disable(gl.BLEND); gl.enable(gl.DEPTH_TEST); }      // the whole room goes blue
  }

  let raf = 0, last = 0, slow = 0, count = -90, was = 0, settled = false;
  function judge(ms) {                                         // can't keep up: draw fewer pixels. If that didn't help (a phone saving power), put them back
    if (was && ms > was * .85) { coarse--; settled = true; resize(); } else if (ms > 23 && coarse < 3) { was = ms; coarse++; resize(); } else was = 0;
  }
  function loop(now) {
    raf = 0; const gap = now - last, dt = clamp(gap / 1000, .001, 1 / 20); last = now;
    if (gap < 250 && document.hasFocus() && !settled && ++count > 0) { slow += gap; if (count === 45) { judge(slow / count); slow = count = 0; } }
    frame(dt); if (open && show && show.up > .2) return; raf = requestAnimationFrame(loop);   // covered by the page: hold still
  }
  function wake() { if (!raf && !reduce) { last = performance.now(); raf = requestAnimationFrame(loop); } }
  function still() { hand.p = home(); aim.p = home(); room = 1; lamp = .80; core.n.fill(stop.down ? .06 : 1); for (const r of RODS) r.u = stop.down ? 0 : .5; stop.y = stop.down ? -.044 : 0; glow(); SEA.step(1, .01); ripple(1 / 60); hand.jaw = .32; demon.p = add(berth(), V(0, RAD - DEEP, 0)); driver.p = seat(); driver.ax = seatAx(); for (const o of ITEMS) o.ink = .55; draw(); }

  // ---------- pointer ----------
  function move(e) { mouse.x = e.clientX; mouse.y = e.clientY; mouse.touch = e.pointerType !== 'mouse'; mouse.in = !(mouse.touch && !mouse.down); mouse.quiet = 0; if (script && script.idle && mouse.in && (!script.errand || mouse.down || inReach(mouse.x, mouse.y))) { script = null; drop(); }
    const q = onto(mouse.x, mouse.y), was = mouse.q; mouse.q = mouse.in ? q : null; if (!was || !mouse.in || held || show || demon.part || script || !onPool(q) || from && from.core || demon.eyed || Math.hypot(q[0] - demon.p[0], q[2] - demon.p[2]) < .5) return;      // your hand on the water
    const d = Math.hypot(q[0] - was[0], q[2] - was[2]), n = Math.min(12, Math.ceil(d / .09)); for (let i = 1; i <= n; i++) { const p = mix(was, q, i / n); push(p[0], p[2], .065, -(mouse.down ? .044 : .024) * Math.min(d / n, .09) / .09); }
  }
  let from = null, moved = false;
  function sweep(x0, y0, x1, y1) {                             // press anywhere and drag: the first thing you come across, you take along
    if (!from || from.it || from.toy || from.link || held || demon.part || demon.want || script || show) return;
    const n = Math.max(1, Math.min(60, Math.ceil(Math.hypot(x1 - x0, y1 - y0) / 7))); for (let i = 1; i <= n; i++) {
      const x = lerp(x0, x1, i / n), y = lerp(y0, y1, i / n), it = near(x, y), toy = overDemon(x, y);
      if (it && gap(it, x, y) < Math.max(mouse.touch ? 30 : 24, F * .019)) { Object.assign(from, { it, x, y, core: false, water: false }); moved = true; take(it); if (it.page) load(it.page); mouse.ox = it.sx - x; mouse.oy = it.sy - y; return; }
      if (toy) { Object.assign(from, { toy, x, y, h: .15, core: false, water: false, swept: true }); demon.want = toy; return; }
    }
  }
  addEventListener('pointerdown', e => {
    if (!e.isPrimary || !plain(e) || open || show || reduce || e.target.closest('header a')) return;
    const link = e.target.closest('#rods a'); mouse.down = true; move(e); moved = false; if (script) { from = e.target.closest('button') ? null : { x: e.clientX, y: e.clientY, t: T, link }; return; } const fixed = !link && onControl(mouse.x, mouse.y); from = { x: e.clientX, y: e.clientY, t: T, it: !fixed && near(mouse.x, mouse.y) || link && ITEMS.find(i => i.el === link), link }; mouse.ox = mouse.oy = 0;
    if (e.target.closest('button')) { from = null; return; } if (from.it) { if (!link && !held && !show) { take(from.it); if (from.it.page) load(from.it.page); mouse.ox = from.it.sx - from.x; mouse.oy = from.it.sy - from.y; } return; } if (fixed) return; const toy = overDemon(e.clientX, e.clientY); if (toy) { from.toy = toy; from.h = .15; demon.want = toy; } else if (onCore(e.clientX, e.clientY) && !stop.down) from.core = true; else { const q = onto(e.clientX, e.clientY); if (onPool(q)) { from.water = true; if (mouse.touch) splash(q[0], q[2], .15); } }
  });
  addEventListener('pointermove', e => {
    if (!e.isPrimary || open) return; const x0 = mouse.x, y0 = mouse.y; move(e); if (mouse.down) sweep(x0, y0, mouse.x, mouse.y); if (from && from.core && Math.hypot(e.clientX - from.x, e.clientY - from.y) > 18) from.core = false;      // a drag isn't a hold
    if (from && from.it && !show && !script && !moved && Math.hypot(e.clientX - from.x, e.clientY - from.y) > 5) {   // a drag
      moved = true; if (held) return; const it = from.it; take(it); if (it.page) load(it.page); mouse.ox = it.sx - from.x; mouse.oy = it.sy - from.y;
    }
  });
  function up(e) {
    if (!e.isPrimary) return; const f = from; from = null; mouse.down = false; if (mouse.touch) mouse.in = false; if (show) return;      // it's already up there, or on its way back
    if (f && f.toy && !script) {                               // let go of the demon core
      const tap = Math.hypot(e.clientX - f.x, e.clientY - f.y) < 7; mouse.ox = mouse.oy = 0; if (demon.want || tap && !driver.out) { if (e.type === 'pointerup' && !f.swept) stunt(); else demon.want = demon.part = null; return; }
      if (demon.part === 'driver') { run(putBack(), { chore: true }); return; }
      if (demon.part) { demon.part = null; const v = hand.v, k = Math.min(1, 5 / (len(v) || 1)); demon.v = V(v[0] * k, v[1] * k + .3, v[2] * k); demon.w = V(v[2] * .8, 0, -v[0] * .8); return; }
    }
    if (f && f.core && charge > .01) push(0, 0, .4, .004 + .012 * charge);
    if (held && !script) {                                     // only a rod that has been pulled right out opens. Anything less and it sinks back into its slot
      const it = held, yank = moved && reach(mouse.x + mouse.ox, mouse.y + mouse.oy)[1] - KNOB > REACH, x = clamp(aim.p[0], -1.6, 1.6); mouse.ox = mouse.oy = 0;
      if (eager && !it.page && (it.free || yank) && e.type === 'pointerup') it.went = visit(it);
      if (it.free) present(it); else if (yank && !it.grip) fetch(it); else if (yank) run([{ to: () => V(x * .4 + it.x * .6, KNOB + REACH + .7, 0), d: .5, jaw: 0, until: () => it.free }, { to: () => V(x, clear, 0), d: .30, jaw: 0, end: () => present(it) }]);   // pulled all the way, but faster than the rod could follow: it finishes the move
      else drop();
    }
    setTimeout(() => { moved = false; }, 60);
  }
  addEventListener('pointerup', up); addEventListener('pointercancel', up);
  document.addEventListener('pointerleave', () => { mouse.in = false; });
  for (const it of ITEMS) {
    it.el.addEventListener('dragstart', e => e.preventDefault());
    it.el.addEventListener('click', e => {
      if (!plain(e)) return; if (!moved && !open && !it.page && (reduce || eager)) return;      // the browser opens it, in a new tab
      e.preventDefault(); if (moved || open) return; if (reduce) { whenReady(it.page, () => { unroll(it.page.frame, null, 1); showPage(it.page); }); return; } fetch(it);
    });
    if (it.page) for (const t of ['pointerenter', 'focus']) it.el.addEventListener(t, () => load(it.page));
  }

  // ---------- start: the core comes up, then the lights, and the robot wakes ----------
  root.classList.add('gl'); root.classList.toggle('still', reduce); if (!reduce) flag(root, 'dark', true);
  resize(); { const h = park(); aim.p = h.slice(); hand.p = h.slice(); demon.p = add(berth(), Y, RAD - DEEP); }
  addEventListener('resize', () => { resize(); if (reduce) still(); else { refit(); wake(); } });
  document.fonts.ready.then(() => { resize(); if (reduce) still(); });
  if (reduce) still(); else { last = performance.now(); raf = requestAnimationFrame(loop); }
  setTimeout(() => { for (const k in PAGES) load(PAGES[k]); }, 1500);
})();
