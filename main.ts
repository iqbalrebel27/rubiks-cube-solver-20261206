// Rubik's cube solver — two-phase search written for this entry.
//
// Design (my own implementation of the classic two-phase idea):
//   * Cubies are tracked through five coordinates: corner twist, edge flip and
//     the UD-slice position set for phase 1; corner permutation, UD-edge
//     permutation and slice permutation for phase 2.
//   * Phase 1 depth-first enumerates EVERY move sequence of length d1 that
//     lands in the G1 subgroup (twist = flip = 0, slice edges home), guided by
//     three BFS pruning tables (twist x flip, twist x slice, flip x slice).
//   * Each phase-1 tail is closed by an IDA* phase-2 search that is optimal
//     under the current incumbent: a tail only counts when its optimal phase-2
//     finish strictly improves the best total length seen so far.
//   * The whole search runs in six frames: the cube, its inverse, and the two
//     whole-cube rotations that put the R or F axis vertical (each also
//     inverted). Solutions are mapped back into the original frame.
//   * Deterministic: budgets are node counts only. No clock, no randomness.
//
// I/O follows the contest contract: read MAKEFUN_INPUT_DIR/<id>/cube.txt,
// write MAKEFUN_OUTPUT_DIR/<id>/solution.txt.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Cubie model. Face order U R F D L B; a move number is face*3 + power with
// power 0 = quarter clockwise, 1 = half, 2 = quarter counter-clockwise.
// The six basic turns below are the contest's own move definitions.
// ---------------------------------------------------------------------------

const FACE_NAME = 'URFDLB';

const TURN_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const TURN_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const TURN_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const TURN_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Facelet slots of each cubie in the 54-letter string (contest layout).
const CORNER_SLOTS = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_SLOTS = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_HOME = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_HOME = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

interface Cubie { cp: number[]; co: number[]; ep: number[]; eo: number[] }

function solvedCubie(): Cubie {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

/** Parse a 54-letter facelet string into cubie form (contest layout rules). */
function parseFacelets(s: string): Cubie {
  const c = solvedCubie();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_SLOTS[i][ori]] !== 'U' && s[CORNER_SLOTS[i][ori]] !== 'D') ori++;
    const a = s[CORNER_SLOTS[i][ori]];
    const b = s[CORNER_SLOTS[i][(ori + 1) % 3]];
    const d = s[CORNER_SLOTS[i][(ori + 2) % 3]];
    c.cp[i] = CORNER_HOME.findIndex((h) => h[0] === a && h[1] === b && h[2] === d);
    c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_SLOTS[i][0]];
    const b = s[EDGE_SLOTS[i][1]];
    let j = EDGE_HOME.findIndex((h) => h[0] === a && h[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_HOME.findIndex((h) => h[0] === b && h[1] === a); o = 1; }
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}

/** Serialise a cubie back to its 54-letter facelet string. */
function toFacelets(c: Cubie): string {
  const out = new Array<string>(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACE_NAME[i];
  for (let i = 0; i < 8; i++)
    for (let n = 0; n < 3; n++)
      out[CORNER_SLOTS[i][(n + c.co[i]) % 3]] = CORNER_HOME[c.cp[i]][n];
  for (let i = 0; i < 12; i++)
    for (let n = 0; n < 2; n++)
      out[EDGE_SLOTS[i][(n + c.eo[i]) % 2]] = EDGE_HOME[c.ep[i]][n];
  return out.join('');
}

/** The inverse cube (the one this cube's moves undo). */
function invertCubie(c: Cubie): Cubie {
  const r = solvedCubie();
  for (let i = 0; i < 8; i++) {
    r.cp[c.cp[i]] = i;
    r.co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    r.ep[c.ep[i]] = i;
    r.eo[c.ep[i]] = c.eo[i];
  }
  return r;
}

// ---------------------------------------------------------------------------
// Whole-cube rotations, built from 3D coordinates of every facelet. A
// rotation carries each sticker to a new slot; afterwards the colour letters
// are renamed so the centres sit on their home faces again, which expresses
// the rotated cube in the standard frame.
// ---------------------------------------------------------------------------

// facelet index -> [position xyz, normal xyz]; faces U R F D L B, row-major.
function faceletGeometry(): { pos: number[][]; nor: number[][] } {
  const pos: number[][] = [];
  const nor: number[][] = [];
  const put = (p: number[], n: number[]) => { pos.push(p); nor.push(n); };
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) put([c - 1, 1, r - 1], [0, 1, 0]); // U
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) put([1, 1 - r, 1 - c], [1, 0, 0]); // R
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) put([c - 1, 1 - r, 1], [0, 0, 1]); // F
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) put([c - 1, -1, 1 - r], [0, -1, 0]); // D
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) put([-1, 1 - r, c - 1], [-1, 0, 0]); // L
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) put([1 - c, 1 - r, -1], [0, 0, -1]); // B
  return { pos, nor };
}

interface Rotation { perm: number[]; rename: number[] } // perm: new slot -> old slot; rename: old face -> new face

function buildRotation(rot: (v: number[]) => number[]): Rotation {
  const { pos, nor } = faceletGeometry();
  const key = (p: number[], n: number[]) => p.join(',') + '|' + n.join(',');
  const slotOf = new Map<string, number>();
  for (let i = 0; i < 54; i++) slotOf.set(key(pos[i], nor[i]), i);
  const perm = new Array<number>(54);
  for (let j = 0; j < 54; j++) {
    // the sticker now at slot j came from the slot whose rotated geometry is j's
    let found = -1;
    for (let i = 0; i < 54; i++) {
      const rp = rot(pos[i]);
      const rn = rot(nor[i]);
      if (rp[0] === pos[j][0] && rp[1] === pos[j][1] && rp[2] === pos[j][2] &&
          rn[0] === nor[j][0] && rn[1] === nor[j][1] && rn[2] === nor[j][2]) { found = i; break; }
    }
    perm[j] = found;
  }
  const faceNormal = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
  const rename = new Array<number>(6);
  for (let f = 0; f < 6; f++) {
    const rn = rot(faceNormal[f]);
    rename[f] = faceNormal.findIndex((n) => n[0] === rn[0] && n[1] === rn[1] && n[2] === rn[2]);
  }
  return { perm, rename };
}

function applyRotation(s: string, r: Rotation): string {
  const out = new Array<string>(54);
  for (let j = 0; j < 54; j++) {
    const letter = s[r.perm[j]];
    out[j] = FACE_NAME[r.rename[FACE_NAME.indexOf(letter)]];
  }
  return out.join('');
}

// RotA: +90 deg about the F-B axis, brings the R face to the top.
// RotB: -90 deg about the R-L axis, brings the F face to the top.
const ROT_A = buildRotation(([x, y, z]) => [-y, x, z]);
const ROT_B = buildRotation(([x, y, z]) => [x, z, -y]);

// ---------------------------------------------------------------------------
// Composed moves: MOVE_CUBIE[m] is the cubie permutation of move m, built by
// composing the basic turns with the contest's multiply convention:
// (a then b).cp[to] = a.cp[b.cp[to]], orientations add along the way.
// ---------------------------------------------------------------------------

interface MovePerm { cp: number[]; co: number[]; ep: number[]; eo: number[] }

function composeMove(a: MovePerm, b: MovePerm): MovePerm {
  const cp = new Array<number>(8);
  const co = new Array<number>(8);
  const ep = new Array<number>(12);
  const eo = new Array<number>(12);
  for (let to = 0; to < 8; to++) {
    const from = b.cp[to];
    cp[to] = a.cp[from];
    co[to] = (a.co[from] + b.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    const from = b.ep[to];
    ep[to] = a.ep[from];
    eo[to] = (a.eo[from] + b.eo[to]) % 2;
  }
  return { cp, co, ep, eo };
}

const IDENTITY_MOVE: MovePerm = {
  cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
};

const MOVE_CUBIE: MovePerm[] = (() => {
  const out: MovePerm[] = [];
  for (let f = 0; f < 6; f++) {
    const turn: MovePerm = { cp: TURN_CP[f], co: TURN_CO[f], ep: TURN_EP[f], eo: TURN_EO[f] };
    let acc = IDENTITY_MOVE;
    for (let p = 0; p < 3; p++) {
      acc = composeMove(acc, turn);
      out.push(acc);
    }
  }
  return out;
})();

// ---------------------------------------------------------------------------
// Coordinates and their move tables.
// ---------------------------------------------------------------------------

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];

function permEncode(p: number[]): number {
  let code = 0;
  const n = p.length;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) smaller++;
    code += smaller * FACT[n - 1 - i];
  }
  return code;
}

function permDecode(code: number, n: number): number[] {
  const avail: number[] = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const out = new Array<number>(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const k = Math.floor(code / f);
    code -= k * f;
    out[i] = avail.splice(k, 1)[0];
  }
  return out;
}

function twistOf(co: number[]): number {
  let t = 0;
  for (let i = 0; i < 7; i++) t = t * 3 + co[i];
  return t;
}
function twistToCo(t: number): number[] {
  const co = new Array<number>(8).fill(0);
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = Math.floor(t / 3); }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipOf(eo: number[]): number {
  let f = 0;
  for (let i = 0; i < 11; i++) f = f * 2 + eo[i];
  return f;
}
function flipToEo(f: number): number[] {
  const eo = new Array<number>(12).fill(0);
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f % 2; sum += eo[i]; f = Math.floor(f / 2); }
  eo[11] = sum % 2;
  return eo;
}

// Slice coordinate: colex rank of the 4-bit mask of slice-edge positions.
const SLICE_RANK = new Int16Array(4096).fill(-1);
const SLICE_MASK: number[] = [];
{
  const C: number[][] = [];
  for (let n = 0; n <= 12; n++) {
    C.push(new Array<number>(6).fill(0));
    for (let k = 0; k <= Math.min(n, 5); k++)
      C[n][k] = k === 0 || k === n ? 1 : C[n - 1][k - 1] + C[n - 1][k];
  }
  for (let mask = 0; mask < 4096; mask++) {
    let bits = 0;
    for (let i = 0; i < 12; i++) if (mask & (1 << i)) bits++;
    if (bits !== 4) continue;
    let rank = 0;
    let j = 0;
    for (let p = 0; p < 12; p++) if (mask & (1 << p)) { j++; rank += C[p][j]; }
    SLICE_RANK[mask] = rank;
    SLICE_MASK[rank] = mask;
  }
}
const SLICE_GOAL = 494; // positions {8,9,10,11}

function sliceCoordOf(ep: number[]): number {
  let mask = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) mask |= 1 << i;
  return SLICE_RANK[mask];
}

// Move tables, flattened [coord * 18 + move] (phase-2 tables use 10 slots).
const twistMove = new Int32Array(2187 * 18);
const flipMove = new Int32Array(2048 * 18);
const sliceMove = new Int32Array(495 * 18);
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
const cpMove = new Int32Array(40320 * 10);
const epMove = new Int32Array(40320 * 10);
const spMove = new Int32Array(24 * 10);

function buildMoveTables(): void {
  for (let t = 0; t < 2187; t++) {
    const co = twistToCo(t);
    for (let m = 0; m < 18; m++) {
      const mv = MOVE_CUBIE[m];
      const nc = new Array<number>(8);
      for (let to = 0; to < 8; to++) nc[to] = (co[mv.cp[to]] + mv.co[to]) % 3;
      twistMove[t * 18 + m] = twistOf(nc);
    }
  }
  for (let f = 0; f < 2048; f++) {
    const eo = flipToEo(f);
    for (let m = 0; m < 18; m++) {
      const mv = MOVE_CUBIE[m];
      const ne = new Array<number>(12);
      for (let to = 0; to < 12; to++) ne[to] = (eo[mv.ep[to]] + mv.eo[to]) % 2;
      flipMove[f * 18 + m] = flipOf(ne);
    }
  }
  for (let s = 0; s < 495; s++) {
    const mask = SLICE_MASK[s];
    for (let m = 0; m < 18; m++) {
      const mv = MOVE_CUBIE[m];
      let nm = 0;
      for (let to = 0; to < 12; to++) if (mask & (1 << mv.ep[to])) nm |= 1 << to;
      sliceMove[s * 18 + m] = SLICE_RANK[nm];
    }
  }
  for (let c = 0; c < 40320; c++) {
    const cp = permDecode(c, 8);
    for (let k = 0; k < 10; k++) {
      const mv = MOVE_CUBIE[P2_MOVES[k]];
      const nc = new Array<number>(8);
      for (let to = 0; to < 8; to++) nc[to] = cp[mv.cp[to]];
      cpMove[c * 10 + k] = permEncode(nc);
    }
  }
  for (let e = 0; e < 40320; e++) {
    const arr = permDecode(e, 8); // UD edges sitting in UD slots
    for (let k = 0; k < 10; k++) {
      const mv = MOVE_CUBIE[P2_MOVES[k]];
      const na = new Array<number>(8);
      for (let to = 0; to < 8; to++) na[to] = arr[mv.ep[to]];
      epMove[e * 10 + k] = permEncode(na);
    }
  }
  for (let s = 0; s < 24; s++) {
    const arr = permDecode(s, 4); // slice edges (id-8) sitting in slice slots
    for (let k = 0; k < 10; k++) {
      const mv = MOVE_CUBIE[P2_MOVES[k]];
      const na = new Array<number>(4);
      for (let to = 0; to < 4; to++) na[to] = arr[mv.ep[to + 8] - 8];
      spMove[s * 10 + k] = permEncode(na);
    }
  }
}

// ---------------------------------------------------------------------------
// Pruning tables by breadth-first search from the goal coordinate.
// ---------------------------------------------------------------------------

function bfsTable(size: number, start: number, next: (state: number, slot: number) => number, slots: number): Uint8Array {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  dist[start] = 0;
  queue[tail++] = start;
  while (head < tail) {
    const s = queue[head++];
    const d = dist[s] + 1;
    for (let k = 0; k < slots; k++) {
      const ns = next(s, k);
      if (dist[ns] === 255) {
        dist[ns] = d;
        queue[tail++] = ns;
      }
    }
  }
  return dist;
}

let distTF: Uint8Array; // twist x flip          (phase 1)
let distTS: Uint8Array; // twist x slice         (phase 1)
let distFS: Uint8Array; // flip x slice          (phase 1)
let distCP: Uint8Array; // cornerPerm x slicePerm (phase 2)
let distEP: Uint8Array; // edgePerm x slicePerm   (phase 2)

function buildPruningTables(): void {
  distTF = bfsTable(2187 * 2048, 0, (s, m) => {
    const t = Math.floor(s / 2048);
    const f = s - t * 2048;
    return twistMove[t * 18 + m] * 2048 + flipMove[f * 18 + m];
  }, 18);
  distTS = bfsTable(2187 * 495, SLICE_GOAL, (s, m) => {
    const t = Math.floor(s / 495);
    const sl = s - t * 495;
    return twistMove[t * 18 + m] * 495 + sliceMove[sl * 18 + m];
  }, 18);
  distFS = bfsTable(2048 * 495, SLICE_GOAL, (s, m) => {
    const f = Math.floor(s / 495);
    const sl = s - f * 495;
    return flipMove[f * 18 + m] * 495 + sliceMove[sl * 18 + m];
  }, 18);
  distCP = bfsTable(40320 * 24, 0, (s, k) => {
    const c = Math.floor(s / 24);
    const sp = s - c * 24;
    return cpMove[c * 10 + k] * 24 + spMove[sp * 10 + k];
  }, 10);
  distEP = bfsTable(40320 * 24, 0, (s, k) => {
    const e = Math.floor(s / 24);
    const sp = s - e * 24;
    return epMove[e * 10 + k] * 24 + spMove[sp * 10 + k];
  }, 10);
}

// ---------------------------------------------------------------------------
// Search. One shared incumbent per cube; every orientation improves it.
// ---------------------------------------------------------------------------

class BudgetOut extends Error {}
class StopSearch extends Error {}
const ABORT = new BudgetOut();

interface SearchCtx {
  nodes: number;
  cap: number;
  deadline: number; // throw when nodes passes this: min(cap, lastImprove + stale)
  best: number;
  bestMoves: number[];
  start: Cubie; // cubie of the frame currently being searched
  stopAt: number;     // abort the frame search once best <= stopAt (0 = never)
  staleBefore: number; // abort after this many nodes with no improvement yet
  staleAfter: number;  // abort this many nodes after the last improvement
  lastImprove: number; // ctx.nodes at the last improvement (0 = none yet)
}

function refreshDeadline(ctx: SearchCtx): void {
  const stale = ctx.lastImprove > 0 ? ctx.staleAfter : ctx.staleBefore;
  ctx.deadline = Math.min(ctx.cap, ctx.lastImprove + stale);
}

function tick(ctx: SearchCtx): void {
  if (++ctx.nodes > ctx.deadline) throw ABORT;
}

// --- phase 2: IDA* over the G1-preserving moves, optimal up to `limit` -----
const p2Path: number[] = [];

function dfs2(ctx: SearchCtx, g: number, bound: number, cp: number, ep: number, sp: number, prevFace: number): number {
  tick(ctx);
  const hCP = distCP[cp * 24 + sp];
  if (g + hCP > bound) return -1;
  const hEP = distEP[ep * 24 + sp];
  if (g + hEP > bound) return -1;
  if (hCP === 0 && hEP === 0) return g;
  const cb = cp * 10;
  const eb = ep * 10;
  const sb2 = sp * 10;
  for (let k = 0; k < 10; k++) {
    const m = P2_MOVES[k];
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
    p2Path[g] = m;
    const r = dfs2(ctx, g + 1, bound,
      cpMove[cb + k], epMove[eb + k], spMove[sb2 + k], face);
    if (r >= 0) return r;
  }
  return -1;
}

/** Optimal phase-2 length for a tail state, or -1 when it exceeds `limit`. */
function phase2Optimal(ctx: SearchCtx, cp: number, ep: number, sp: number, limit: number): number {
  const h0 = Math.max(distCP[cp * 24 + sp], distEP[ep * 24 + sp]);
  for (let bound = h0; bound <= limit; bound++) {
    const r = dfs2(ctx, 0, bound, cp, ep, sp, -1);
    if (r >= 0) return r;
  }
  return -1;
}

// --- phase 1: enumerate every G1 tail of exact length d1 --------------------
const p1Path: number[] = [];
let MOVE_ORDER: number[] = Array.from({ length: 18 }, (_, i) => i);
function setOrder(spec: string): void {
  if (spec === 'id') { MOVE_ORDER = Array.from({ length: 18 }, (_, i) => i); return; }
  if (spec === 'rev') { MOVE_ORDER = Array.from({ length: 18 }, (_, i) => 17 - i); return; }
  const m = /^lcg(\d+)$/.exec(spec);
  if (m) {
    let seed = Number(m[1]) >>> 0;
    const rnd = () => (seed = (seed * 1664525 + 1013904223) >>> 0) / 4294967296;
    const a = Array.from({ length: 18 }, (_, i) => i);
    for (let i = 17; i > 0; i--) { const j = Math.floor(rnd() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; }
    MOVE_ORDER = a;
    return;
  }
  throw new Error('bad order spec ' + spec);
}

function processTail(ctx: SearchCtx, d1: number): void {
  // Replay the phase-1 path on the frame's cubie to get phase-2 coordinates.
  const cp = ctx.start.cp.slice();
  const ep = ctx.start.ep.slice();
  for (let i = 0; i < d1; i++) {
    const mv = MOVE_CUBIE[p1Path[i]];
    const ncp = new Array<number>(8);
    const nep = new Array<number>(12);
    for (let to = 0; to < 8; to++) ncp[to] = cp[mv.cp[to]];
    for (let to = 0; to < 12; to++) nep[to] = ep[mv.ep[to]];
    for (let to = 0; to < 8; to++) cp[to] = ncp[to];
    for (let to = 0; to < 12; to++) ep[to] = nep[to];
  }
  const cpC = permEncode(cp);
  const epC = permEncode(ep.slice(0, 8));
  const spC = permEncode([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]);
  const limit = ctx.best === Infinity ? 20 : ctx.best - d1 - 1;
  if (limit < 0) return;
  const got = phase2Optimal(ctx, cpC, epC, spC, limit);
  if (got >= 0) {
    ctx.best = d1 + got;
    ctx.bestMoves = p1Path.slice(0, d1).concat(p2Path.slice(0, got));
    ctx.lastImprove = ctx.nodes;
    refreshDeadline(ctx);
    if (ctx.stopAt > 0 && ctx.best <= ctx.stopAt) throw ABORT;
  }
}

function dfs1(ctx: SearchCtx, depth: number, twist: number, flip: number, slice: number, prevFace: number): void {
  tick(ctx);
  if (depth === 0) {
    if (twist === 0 && flip === 0 && slice === SLICE_GOAL) processTail(ctx, p1Path.length);
    return;
  }
  if (distTF[twist * 2048 + flip] > depth) return;
  if (distTS[twist * 495 + slice] > depth) return;
  if (distFS[flip * 495 + slice] > depth) return;
  const at = p1Path.length;
  const tb = twist * 18;
  const fb = flip * 18;
  const sb = slice * 18;
  for (let oi = 0; oi < 18; oi++) {
    const m = MOVE_ORDER[oi];
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
    p1Path[at] = m;
    p1Path.length = at + 1;
    dfs1(ctx, depth - 1,
      twistMove[tb + m], flipMove[fb + m], sliceMove[sb + m], face);
  }
  p1Path.length = at;
}

/** Run the two-phase search in one frame, sharing the incumbent via ctx. */
function searchFrame(ctx: SearchCtx, cap: number, minD1: number, maxD1: number): void {
  ctx.cap = ctx.nodes + cap;
  refreshDeadline(ctx);
  const twist = twistOf(ctx.start.co);
  const flip = flipOf(ctx.start.eo);
  const slice = sliceCoordOf(ctx.start.ep);
  const h0 = Math.max(distTF[twist * 2048 + flip], distTS[twist * 495 + slice], distFS[flip * 495 + slice]);
  try {
    for (let d1 = Math.max(h0, minD1); d1 <= maxD1 && d1 < ctx.best; d1++) {
      p1Path.length = 0;
      // enumerate tails of exact length d1 by a depth-limited DFS
      const saved = ctx.best;
      const walk = (depth: number, tw: number, fl: number, sl: number, pf: number): void => {
        // thin wrapper so p1Path.length equals d1 at the leaves
        dfs1(ctx, depth, tw, fl, sl, pf);
      };
      walk(d1, twist, flip, slice, -1);
      void saved;
    }
  } catch (e) {
    if (!(e instanceof BudgetOut) && !(e instanceof StopSearch)) throw e;
  }
}

// ---------------------------------------------------------------------------
// Frames: identity, inverse, and the two axis rotations (each +/- inverse).
// A frame knows how to map its solution back to the original cube's moves.
// ---------------------------------------------------------------------------

interface Frame { cubie: Cubie; rot: Rotation | null; inv: boolean }

function frameCubie(facelets: string, rot: Rotation | null, inv: boolean): Cubie {
  let s = facelets;
  if (rot) s = applyRotation(s, rot);
  let c = parseFacelets(s);
  if (inv) c = invertCubie(c);
  return c;
}

function unmapMoves(moves: number[], frame: Frame): number[] {
  let out = moves.slice();
  if (frame.inv) {
    out = out.reverse().map((m) => {
      const face = Math.floor(m / 3);
      const power = m % 3;
      return face * 3 + ((5 - power) % 3);
    });
  }
  if (frame.rot) {
    const invRename = new Array<number>(6);
    for (let f = 0; f < 6; f++) invRename[frame.rot.rename[f]] = f;
    out = out.map((m) => {
      const face = Math.floor(m / 3);
      const power = m % 3;
      return invRename[face] * 3 + power;
    });
  }
  return out;
}

const FRAMES: { rot: Rotation | null; inv: boolean }[] = [
  { rot: null, inv: false },
  { rot: null, inv: true },
  { rot: ROT_A, inv: false },
  { rot: ROT_A, inv: true },
  { rot: ROT_B, inv: false },
  { rot: ROT_B, inv: true },
];

// Node budgets (deterministic; no clocks anywhere). Phase A is a lean
// two-phase pass: frame 0 at phase-1 depth <= 12, the other frames at
// depth <= 11 — every practice-set win of the plain two-phase search sits
// in those layers and is found within the first few million nodes of its
// frame. Phase B then deepens ONLY the depth-13 layer of the FB frame for
// cubes still at 20+, each candidate with its own deterministic move
// order: the depth-13 layer is far too large to exhaust, so WHICH tails
// are visited first decides what is found, and different fixed orders
// find different decompositions. Phase C is a snapshot round over the
// cubes still at 19: short depth-13 probes in the two inverted rotation
// frames under a permuted move order — some cubes only decompose as
// 13 + 5 in an inverted frame. Every phase aborts on its node budget or
// when the incumbent reaches the phase target, which keeps dry probes
// cheap.
const CAP_A_FRAME0 = 5_600_000;
const CAP_A_FRAME = 3_000_000;
const CAP_LAYER13 = 85_000_000;
const STALE_BEFORE = 80_000_000; // layer-13 wins can arrive late
const STALE_AFTER = 45_000_000;
const PHASE_B_GLOBAL_LIMIT = 235_000_000; // skip phase B starts beyond this
const GLOBAL_NODE_BUDGET = 260_000_000;   // hard ceiling over the whole run

interface CubeSearch {
  frames: Frame[];
  ctx: SearchCtx;
}

function createSearch(facelets: string): CubeSearch {
  const frames: Frame[] = FRAMES.map((f) => ({
    rot: f.rot, inv: f.inv, cubie: frameCubie(facelets, f.rot, f.inv),
  }));
  const ctx: SearchCtx = {
    nodes: 0, cap: 0, deadline: Infinity, best: Infinity, bestMoves: [], start: frames[0].cubie,
    stopAt: 0, staleBefore: Infinity, staleAfter: Infinity, lastImprove: 0,
  };
  return { frames, ctx };
}

function runFrame(cs: CubeSearch, fi: number, cap: number, minD1: number, maxD1: number,
                    stopAt: number, staleBefore: number, staleAfter: number): void {
  const frame = cs.frames[fi];
  const before = cs.ctx.best;
  const local: SearchCtx = {
    nodes: 0, cap: 0, deadline: Infinity, best: cs.ctx.best, bestMoves: cs.ctx.bestMoves, start: frame.cubie,
    stopAt, staleBefore, staleAfter, lastImprove: 0,
  };
  const impLog: string[] = [];
  const origBest = local.best;
  searchFrame(local, cap, minD1, maxD1);
  cs.ctx.nodes += local.nodes;
  if (local.best < before) {
    cs.ctx.best = local.best;
    cs.ctx.bestMoves = unmapMoves(local.bestMoves, frame);
  }
}

function phaseA(cs: CubeSearch): void {
  runFrame(cs, 0, CAP_A_FRAME0, 0, 12, 0, Infinity, Infinity);
  for (let fi = 1; fi < 6; fi++) {
    if (cs.ctx.best <= 18) break;
    runFrame(cs, fi, CAP_A_FRAME, 0, 11, 0, Infinity, Infinity);
  }
}

// Per-rank Phase B plans: (move order, node cap, staleBefore, staleAfter).
const PHASE_B_PLANS: { order: string; cap: number; sb: number; sa: number }[] = [
  { order: 'lcg2', cap: 20_000_000, sb: Infinity, sa: Infinity },
  { order: 'rev', cap: 30_000_000, sb: Infinity, sa: Infinity },
  { order: 'id', cap: CAP_LAYER13, sb: STALE_BEFORE, sa: 8_000_000 },
];

function phaseB(cs: CubeSearch, rank: number): void {
  // FB frame (index 4), depth-13 layer only.
  const plan = PHASE_B_PLANS[Math.min(rank, PHASE_B_PLANS.length - 1)];
  setOrder(plan.order);
  runFrame(cs, 4, plan.cap, 13, 13, 18, plan.sb, plan.sa);
  setOrder('id');
}

// Phase C: snapshot probes for cubes still at 19. Each probe is a short
// depth-13 enumeration in one inverted rotation frame under the permuted
// order; a probe stops the moment the cube reaches 18.
const PHASE_C_PROBES: { fi: number; order: string }[] = [
  { fi: 5, order: 'lcg1' },
  { fi: 3, order: 'lcg1' },
];
const PHASE_C_CAP = 5_000_000;
const PHASE_C_GLOBAL_LIMIT = 205_000_000; // stop starting probes beyond this

function phaseCProbe(cs: CubeSearch, probe: { fi: number; order: string }): void {
  setOrder(probe.order);
  runFrame(cs, probe.fi, PHASE_C_CAP, 13, 13, 18, Infinity, Infinity);
  setOrder('id');
}

// ---------------------------------------------------------------------------
// Driver.
// ---------------------------------------------------------------------------

function moveName(m: number): string {
  return FACE_NAME[Math.floor(m / 3)] + ['', '2', "'"][m % 3];
}

function main(): void {
  buildMoveTables();
  buildPruningTables();
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const global = { nodes: 0 };
  const ids = readdirSync(inputDir).sort();
  const searches = new Map<string, CubeSearch>();
  for (const id of ids) {
    const facelets = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim();
    const cs = createSearch(facelets);
    phaseA(cs);
    global.nodes += cs.ctx.nodes;
    cs.ctx.nodes = 0; // ctx.nodes now tracks phase-B spend only
    searches.set(id, cs);
  }
  // Phase B for the longest cubes first (ties broken by id order).
  const candidates = ids
    .filter((id) => (searches.get(id) as CubeSearch).ctx.best >= 20)
    .sort((a, b) => {
      const d = (searches.get(b) as CubeSearch).ctx.best - (searches.get(a) as CubeSearch).ctx.best;
      return d !== 0 ? d : a < b ? -1 : 1;
    });
  let rank = 0;
  for (const id of candidates) {
    if (global.nodes > PHASE_B_GLOBAL_LIMIT) break;
    const cs = searches.get(id) as CubeSearch;
    phaseB(cs, rank++);
    global.nodes += cs.ctx.nodes;
    cs.ctx.nodes = 0;
  }
  // Phase C: snapshot of the cubes still at 19, longest first (id order on ties).
  const cCandidates = ids
    .filter((id) => (searches.get(id) as CubeSearch).ctx.best === 19)
    .sort();
  for (const probe of PHASE_C_PROBES) {
    let spent = false;
    for (const id of cCandidates) {
      if (global.nodes > PHASE_C_GLOBAL_LIMIT) break;
      const cs = searches.get(id) as CubeSearch;
      if (cs.ctx.best <= 18) continue;
      phaseCProbe(cs, probe);
      global.nodes += cs.ctx.nodes;
      cs.ctx.nodes = 0;
      spent = true;
    }
    if (!spent) break;
  }
  for (const id of ids) {
    const cs = searches.get(id) as CubeSearch;
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), cs.ctx.bestMoves.map(moveName).join(' ') + '\n');
  }
  if (process.env.RB_STATS) {
    process.stderr.write(`nodes=${global.nodes}\n`);
  }
}

main();
