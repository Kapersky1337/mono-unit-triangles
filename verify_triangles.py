#!/usr/bin/env python3
"""Monochromatic equilateral triangles from the Gosset polytopes, E8 and the Leech lattice.

Checks, with exact rational arithmetic and only the Python standard library:
  every 3-colouring of R^5, 4-colouring of R^6, 5-colouring of R^7, 7-colouring of R^8,
  11-colouring of R^20, 15 of R^21, 24 of R^22, 38 of R^23 and 69-colouring of R^24
  contains a monochromatic equilateral triangle (any fixed side length, by scaling), and the same method for
  regular simplices with m vertices: e.g. every 3-colouring of R^7 and 4-colouring of R^8 contains a
  monochromatic regular tetrahedron, every 2-colouring of R^8 a monochromatic regular 5-simplex (6 points),
  and every 41-colouring of R^24 a monochromatic regular tetrahedron (full table in part 4).

Method (one lemma for all cases).  X is a finite set of unit vectors in an n-dimensional space whose pairwise
cosines lie in a known finite set; a triangle is three points with pairwise cosine t (an equilateral triangle).
If I is a triangle-free subset of X and v is in I, the points of I at cosine t from v, projected to v-perp,
have pairwise cosines that are bounded above, which caps their number at `cap`.  If a polynomial p has
nonnegative Gegenbauer coefficients for S^{n-1} and p <= 0 at every cosine other than 1, t and -1, then
   p_0 |I|^2 <= sum_{v,w in I} p(<v,w>) <= |I| (p(1) + cap * max(p(t),0) + max(p(-1),0)),
so |I| <= (p(1) + cap * p(t)^+ + p(-1)^+) / p_0, where p_0 is the mean of p over the sphere.  If c * |I| < |X|,
some colour class of any c-colouring of X has more than |I| points, hence contains a triangle.  For simplices with
m vertices the cap comes from the same bound applied one level down (part 4).

Run:  python3 verify_triangles.py          (about 30 seconds; builds the 196560 Leech minimal vectors)
"""
import itertools, json, os, sys, time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------- exact polynomial helpers ----------
def gegenbauer(n, L):
    """normalised Gegenbauer polynomials for S^{n-1}: G_0..G_L as coefficient lists, G_l(1) = 1"""
    P = [[F(1)], [F(0), F(1)]]
    for l in range(1, L):
        a = [F(0)] + [c * (2 * l + n - 2) for c in P[l]]
        b = [c * l for c in P[l - 1]] + [F(0)] * (len(a) - len(P[l - 1]))
        P.append([(x - y) / (l + n - 2) for x, y in zip(a, b)])
    return P[:L + 1]
def ev(p, t):
    return sum(c * t ** k for k, c in enumerate(p))
def from_roots(roots):
    p = [F(1)]
    for r in roots:
        q = [F(0)] * (len(p) + 1)
        for k, c in enumerate(p):
            q[k + 1] += c; q[k] -= r * c
        p = q
    return p
def gegen_coeffs(p, n):
    """coefficients a_l with p = sum a_l G_l (dimension n)"""
    d = len(p) - 1
    G = gegenbauer(n, max(d, 1))
    rest = list(p) + [F(0)] * (d + 1 - len(p))
    a = [F(0)] * (d + 1)
    for l in range(d, -1, -1):
        a[l] = rest[l] / G[l][l]
        for k in range(l + 1):
            rest[k] -= a[l] * G[l][k]
    assert all(x == 0 for x in rest)
    return a
def certify(name, n, size, cosines, t, cap, roots, shape='triangle'):
    p = from_roots(roots)
    a = gegen_coeffs(p, n)
    assert all(x >= 0 for x in a[1:]) and a[0] > 0, f'{name}: Gegenbauer coefficients not nonnegative: {a}'
    for s in cosines:
        if s not in (t, F(-1)):
            assert ev(p, s) <= 0, f'{name}: p({s}) > 0'
    B = (ev(p, F(1)) + cap * max(ev(p, t), F(0)) + (max(ev(p, F(-1)), F(0)) if F(-1) in cosines else 0)) / a[0]
    Bi = B.numerator // B.denominator
    c = (size - 1) // Bi
    assert c * Bi < size <= (c + 1) * Bi
    print(f'  {name}: |X| = {size} in R^{n}, triangle cosine {t}, local cap {cap}, p vanishes at {[str(r) for r in roots]}:'
          f' {shape}-free sets have at most {Bi} points ({B}), so every {c}-colouring of R^{n} has a monochromatic {shape}')
    return Bi, c

def lemma_bound(n, cosines, t, cap, roots):
    """the bound of the lemma (exact), checking the hypotheses on p"""
    p = from_roots(roots)
    a = gegen_coeffs(p, n)
    assert a[0] > 0 and all(x >= 0 for x in a[1:])
    for s_ in cosines:
        if s_ not in (t, F(-1)):
            assert ev(p, s_) <= 0
    return (ev(p, F(1)) + cap * max(ev(p, t), F(0)) + (max(ev(p, F(-1)), F(0)) if F(-1) in cosines else 0)) / a[0]
def cap_from_cosines(cosines, t, dim):
    """neighbours (cosine t) of a point in a t-triangle-free set: their projections to v-perp have pairwise cosines
    (s - t^2)/(1 - t^2) for s in cosines other than t and -1; Gram (if all < 0) or Rankin (if all <= 0) bounds them"""
    proj = [(s_ - t * t) / (1 - t * t) for s_ in cosines if s_ not in (t, F(-1))]
    mx = max(proj)
    assert mx <= 0
    if mx < 0:
        b = 1 - 1 / mx
        return b.numerator // b.denominator
    return 2 * dim
def floor(x):
    return x.numerator // x.denominator
def nbhd(X, v, t):
    """points at cosine t from v, and the cosines between their projections to v-perp"""
    nrm = dot(v, v)
    N = [w for w in X if F(dot(v, w), nrm) == t]
    out = set()
    for i in range(len(N)):
        for j in range(i + 1, len(N)):
            out.add((F(dot(N[i], N[j]), nrm) - t * t) / (1 - t * t))
    return N, out

# ---------- configurations ----------
def dot(a, b):
    return sum(x * y for x, y in zip(a, b))
def cos_set(X, sample=None):
    idx = range(len(X)) if sample is None else sample
    out = set()
    for i in idx:
        for j in range(len(X)):
            if i != j:
                out.add(F(dot(X[i], X[j])) / dot(X[i], X[i]))
    return out
def rank(X):
    M = [list(map(F, r)) for r in X]
    rk, col = 0, 0
    ncol = len(M[0])
    while rk < len(M) and col < ncol:
        piv = next((i for i in range(rk, len(M)) if M[i][col] != 0), None)
        if piv is None:
            col += 1; continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][col] != 0:
                f = M[i][col] / M[rk][col]
                M[i] = [x - f * y for x, y in zip(M[i], M[rk])]
        rk += 1; col += 1
    return rk
def local_cap_bruteforce(X, t):
    """max over v of the largest subset of {w : cos(v,w) = t} with no two at cosine t (exact search)"""
    best = 0
    nrm = dot(X[0], X[0])
    for v in X:
        N = [w for w in X if F(dot(v, w), nrm) == t]
        adj = {i: {j for j in range(len(N)) if j != i and F(dot(N[i], N[j]), nrm) == t} for i in range(len(N))}
        def grow(size, cand):
            nonlocal_best[0] = max(nonlocal_best[0], size)
            for k, i in enumerate(cand):
                if size + len(cand) - k <= nonlocal_best[0]:
                    return
                grow(size + 1, [j for j in cand[k + 1:] if j not in adj[i]])
        nonlocal_best = [0]
        grow(0, list(range(len(N))))
        best = max(best, nonlocal_best[0])
    return best
def triangles(X, t):
    nrm = dot(X[0], X[0])
    n = len(X)
    A = [[F(dot(X[i], X[j]), nrm) == t for j in range(n)] for i in range(n)]
    return [(i, j, k) for i, j, k in itertools.combinations(range(n), 3) if A[i][j] and A[j][k] and A[i][k]]
def gosset():
    P3 = [tuple(s * (4 * (i in A) - 1) for i in range(8)) for s in (1, -1) for A in itertools.combinations(range(8), 2)]
    P2 = [q for q in P3 if dot(P3[0], q) == 8]
    c2 = [F(sum(q[i] for q in P2), len(P2)) for i in range(8)]
    X2 = [tuple(F(q[i]) - c2[i] for i in range(8)) for q in P2]
    P1 = [v for v in itertools.product((0, 1), repeat=5) if sum(v) % 2 == 0]
    X1 = [tuple(2 * x - 1 for x in v) for v in P1]
    return (X1, P1), (X2, P2), (P3, P3)
def e8():
    R = []
    for i, j in itertools.combinations(range(8), 2):
        for s, u in itertools.product((2, -2), repeat=2):
            v = [0] * 8; v[i] = s; v[j] = u; R.append(tuple(v))
    R += [s for s in itertools.product((1, -1), repeat=8) if s.count(-1) % 2 == 0]
    return R
def golay():
    g = [1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1]
    rows = []
    for s in range(12):
        r = [0] * 23
        for i, b in enumerate(g):
            r[(i + s) % 23] ^= b
        rows.append(r + [sum(r) % 2])
    code = set()
    for m in itertools.product((0, 1), repeat=12):
        w = [0] * 24
        for bit, r in zip(m, rows):
            if bit:
                w = [x ^ y for x, y in zip(w, r)]
        code.add(tuple(w))
    return sorted(code)
def leech_min():
    C = golay()
    wd = {}
    for c in C:
        wd[sum(c)] = wd.get(sum(c), 0) + 1
    assert wd == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}, wd
    V = []
    for c in C:
        if sum(c) == 8:
            pos = [i for i in range(24) if c[i]]
            for signs in itertools.product((2, -2), repeat=8):
                if sum(1 for s in signs if s < 0) % 2 == 0:
                    v = [0] * 24
                    for p, s in zip(pos, signs):
                        v[p] = s
                    V.append(tuple(v))
    for c in C:
        base = [-1 if b else 1 for b in c]
        for j in range(24):
            v = list(base); v[j] = -3 * base[j]; V.append(tuple(v))
    for i, j in itertools.combinations(range(24), 2):
        for s, u in itertools.product((4, -4), repeat=2):
            v = [0] * 24; v[i] = s; v[j] = u; V.append(tuple(v))
    return V

def main():
    t0 = time.time()
    print('1. Gosset polytopes 1_21, 2_21, 3_21 and the E8 roots (4_21)')
    (X1, P1), (X2, P2), (X3, P3) = gosset()
    X8 = e8()
    cases = [('1_21 (5-demicube)', X1, 5, F(1, 5), [F(-3, 5)], 3),
             ('2_21 (Schlafli)', X2, 6, F(1, 4), [F(-1, 2)], 4),
             ('3_21 (Gosset)', X3, 7, F(1, 3), [F(-1, 3)], 5),
             ('4_21 (E8 roots)', X8, 8, F(1, 2), [F(0), F(-1, 2)], 7)]
    bounds = {}
    for name, X, n, t, roots, cexp in cases:
        assert len(set(dot(x, x) for x in X)) == 1
        assert rank(X) == n, (name, rank(X))
        cs = cos_set(X)
        cap = local_cap_bruteforce(X, t)
        T = triangles(X, t)
        print(f'  {name}: {len(X)} points on a sphere spanning R^{n}, cosines {sorted(cs)}, {len(T)} triangles, local cap {cap}')
        Bi, c = certify(name, n, len(X), cs, t, cap, roots)
        assert c == cexp
        bounds[name] = (Bi, T)
    print('\n2. These are best possible for these point sets: triangle-free sets of the bound size, and colourings with one more colour')
    data = json.load(open(os.path.join(HERE, 'colorings.json')))
    for key, name, X in (('1_21', '1_21 (5-demicube)', X1), ('2_21', '2_21 (Schlafli)', X2), ('3_21', '3_21 (Gosset)', X3)):
        d = data[key]
        assert [tuple(p) for p in d['points']] == [tuple(p) for p in (P1 if key == '1_21' else P2 if key == '2_21' else P3)]
        Bi, T = bounds[name]
        S = set(d['triangle_free_set'])
        assert len(S) == Bi and not any(set(tr) <= S for tr in T)
        col = d['colouring']
        assert max(col) + 1 == d['colours'] and not any(col[a] == col[b] == col[c] for a, b, c in T)
        print(f'  {name}: triangle-free set of {len(S)} points; {d["colours"]}-colouring with no monochromatic triangle')
    # E8: two orthogonal frames give 32; 15 frames partition the 120 lines, pairs of frames give 8 colours
    Bi, T = bounds['4_21 (E8 roots)']
    idx = {v: i for i, v in enumerate(X8)}
    lines = [v for v in X8 if v > tuple(-x for x in v)]
    orth = [[dot(a, b) == 0 for b in lines] for a in lines]
    frames = []
    def clique(S, cand):
        if len(S) == 8:
            frames.append(tuple(S)); return
        for k, c in enumerate(cand):
            clique(S + [c], [d for d in cand[k + 1:] if orth[c][d]])
    clique([], list(range(120)))
    by = {l: [f for f in frames if l in f] for l in range(120)}
    def cover(used, chosen):
        if len(used) == 120:
            return chosen
        l = min(x for x in range(120) if x not in used)
        for f in by[l]:
            if not used.intersection(f):
                r = cover(used | set(f), chosen + [f])
                if r:
                    return r
    part = cover(set(), [])
    col = [None] * 240
    for k, f in enumerate(part):
        for l in f:
            col[idx[lines[l]]] = k // 2
            col[idx[tuple(-x for x in lines[l])]] = k // 2
    assert not any(col[a] == col[b] == col[c] for a, b, c in T)
    S = {i for i in range(240) if col[i] == 0}
    assert len(S) == Bi == 32 and not any(set(tr) <= S for tr in T)
    print(f'  4_21 (E8 roots): {len(frames)} orthogonal frames; 15 of them partition the 120 lines; pairing them gives an'
          f' 8-colouring with no monochromatic triangle, each class of two frames a triangle-free set of 32')
    print(f'  ({time.time() - t0:.1f}s)')

    print('\n3. The Leech lattice minimal vectors and sections (coordinates scaled by sqrt 8, norm 32)')
    V = leech_min()
    assert len(V) == 196560 and all(dot(v, v) == 32 for v in V)
    assert all(sum(v) % 8 == 0 or sum(v) % 8 == 4 for v in V)
    # inner products of distinct minimal vectors: integral lattice with minimum norm 4 gives |<v,w>| <= 2 unless w = -v.
    # check it directly from a sample of vectors
    samp = list(range(0, len(V), 9829))
    cs = cos_set(V, samp)
    assert cs == {F(1, 2), F(1, 4), F(0), F(-1, 4), F(-1, 2), F(-1)}, cs
    print(f'  196560 vectors, Golay code weight distribution checked; cosines from {len(samp)} sample vectors: {sorted(cs)}')
    # sections: minimal vectors orthogonal to a scaled root system R inside the D24 part (4(e_i -+ e_j))
    def r(i, j, s=-1):
        v = [0] * 24; v[i] = 4; v[j] = 4 * s; return tuple(v)
    R = {24: [], 23: [r(0, 1)], 22: [r(0, 1), r(1, 2)], 21: [r(0, 1), r(1, 2), r(2, 3)],
         20: [r(0, 1), r(1, 2), r(2, 3), r(2, 3, 1)]}
    expected = {24: 196560, 23: 93150, 22: 49896, 21: 27720, 20: 17400}
    colours = {24: 69, 23: 38, 22: 24, 21: 15, 20: 11}
    for n in sorted(R, reverse=True):
        X = [v for v in V if all(dot(v, w) == 0 for w in R[n])]
        assert len(X) == expected[n], (n, len(X))
        k = 24 - n
        assert rank(R[n]) == k if k else True
        # local cap: neighbours w of v at cosine 1/2 (dot 16) project to v-perp inside an (n-1)-dim space with pairwise
        # projected dot <w,w'> - 8 over norm 24, i.e. cosine (c - 1/4)*4/3 for c in {1/2,1/4,0,-1/4,-1/2,-1};
        # excluding c = 1/2 (a triangle) and c = -1 (w' = -w is not a neighbour) all are <= 0, so Rankin's bound gives 2(n-1)
        proj = sorted({(c - F(1, 4)) * F(4, 3) for c in cs if c not in (F(1, 2), F(-1))})
        assert all(x <= 0 for x in proj)
        cap = 2 * (n - 1)
        Bi, c = certify(f'Leech section, dim {n}', n, len(X), cs, F(1, 2), cap, [F(1, 4), F(0), F(-1, 4), F(-1, 2)])
        assert c == colours[n]

    print('\n4. Regular simplices: an m-clique is m points with pairwise cosine 1/2 (unit edges after scaling)')
    # The lemma only uses the cap.  If I has no m-clique, the neighbours of v in I contain no (m-1)-clique of the link
    # of v, so the cap is the bound for (m-1)-cliques one level down.  The j-fold link at a j-clique C is the set of w
    # with cosine 1/2 to all of C, projected to C-perp (dimension n - j) and normalised; two such w, w' at cosine s
    # get link cosine (2(j+1)s - j)/(j+2) and the edge cosine becomes 1/(j+2).  The note proves which s can occur;
    # here we check the resulting cosine sets along one maximal chain of cliques in E8 and in the Leech lattice.
    from operator import mul
    def ipset(W):
        out = set()
        for i in range(len(W)):
            a = W[i]
            for b in W[i + 1:]:
                out.add(sum(map(mul, a, b)))
        return out
    def link_cos(s, j):
        return (2 * (j + 1) * s - j) / (j + 2)
    def A_E8(j):
        if j == 0:
            return {F(1, 2), F(0), F(-1, 2), F(-1)}
        if j == 1:
            return {F(1, 3), F(-1, 3), F(-1)}
        return {F(1, j + 2), F(-j, j + 2)}
    def A_L(j):
        if j == 0:
            return {F(1, 2), F(1, 4), F(0), F(-1, 4), F(-1, 2), F(-1)}
        if j == 1:
            return {F(1, 3), F(0), F(-1, 3), F(-1)}
        return {F(1, j + 2), F(-(j - 1), 2 * (j + 2)), F(-j, j + 2)}
    def roots_E8(j):
        return [F(0), F(-1, 2)] if j == 0 else [F(-j, j + 2)]
    def roots_L(j):
        return [F(1, 4), F(0), F(-1, 4), F(-1, 2)] if j == 0 else [F(0), F(-1, 3)] if j == 1 else [F(-(j - 1), 2 * (j + 2))]
    def chain_check(X, A, j0, name):
        nrm = dot(X[0], X[0])
        W, C, j, sizes = X, [], 0, []
        while len(W) >= 2:
            if j >= j0:
                got = {link_cos(F(x, nrm), j) for x in ipset(W)}
                assert got <= A(j), (name, j, got)
            sizes.append(len(W))
            C.append(W[0])
            W = [w for w in W if dot(w, C[-1]) * 2 == nrm]
            j += 1
        print(f'  {name}: links along a maximal clique of {len(C)} points have sizes {sizes}; link cosines as claimed')
    chain_check(X8, A_E8, 0, 'E8 roots')
    chain_check(V, A_L, 1, 'Leech minimal vectors')
    def make_bound(A, roots, n):
        memo = {}
        def B(m, j):
            if (m, j) not in memo:
                k = 0 if m == 2 else floor(B(m - 1, j + 1))
                memo[(m, j)] = lemma_bound(n - j, A(j), F(1, j + 2), k, roots(j))
            return memo[(m, j)]
        return B
    B8 = make_bound(A_E8, roots_E8, 8)
    table = []
    for name, j, N, n, exp in (('4_21 (E8 roots)', 0, 240, 8, {3: 7, 4: 4, 6: 2}), ('3_21', 1, 56, 7, {3: 5, 4: 3, 5: 2}),
                               ('2_21', 2, 27, 6, {3: 4}), ('1_21', 3, 16, 5, {3: 3})):
        for m, cexp in exp.items():
            Bi = floor(B8(m, j)); c = (N - 1) // Bi
            assert c == cexp and c > n // (m - 1)
            table.append((m, n, c, name, Bi))
    for n, N, exp in ((24, 196560, {3: 69, 4: 41, 5: 22, 6: 12, 7: 8, 8: 5}), (23, 93150, {3: 38, 4: 22, 5: 12, 6: 7, 7: 4}),
                      (22, 49896, {3: 24, 4: 14, 5: 8}), (21, 27720, {3: 15, 4: 9}), (20, 17400, {3: 11, 4: 7})):
        BL = make_bound(A_L, roots_L, n)
        for m, cexp in exp.items():
            Bi = floor(BL(m, 0)); c = (N - 1) // Bi
            assert c == cexp and c > n // (m - 1)
            table.append((m, n, c, f'Leech, dim {n}', Bi))
    for m, n, c, name, Bi in sorted(table):
        print(f'  {m} points: {name}: sets with no {m}-clique have at most {Bi} points, so every {c}-colouring of R^{n}'
              f' has a monochromatic regular simplex with {m} vertices (the simplex construction gives {n // (m - 1)})')
    # sharpness: in E8 a union of m-1 frames has no m-clique (two of any m lines share a frame), so ceil(15/(m-1))
    # colours suffice: 5 for tetrahedra and 3 for m = 6, matching the 4 and 2 forced above.  Check the 5-colouring.
    adj8 = [{j for j in range(240) if dot(X8[i], X8[j]) == 4} for i in range(240)]
    col5 = [None] * 240
    for k, f in enumerate(part):
        for l in f:
            col5[idx[lines[l]]] = k // 3
            col5[idx[tuple(-x for x in lines[l])]] = k // 3
    ntet = mono = 0
    for a in range(240):
        for b in adj8[a]:
            if b <= a:
                continue
            ab = adj8[a] & adj8[b]
            for c_ in ab:
                if c_ <= b:
                    continue
                for d_ in ab & adj8[c_]:
                    if d_ > c_:
                        ntet += 1
                        mono += col5[a] == col5[b] == col5[c_] == col5[d_]
    assert ntet == 241920 and mono == 0
    print(f'  E8: grouping the 15 frames in threes 5-colours the roots with none of the {ntet} regular tetrahedra monochromatic')
    nrm3 = dot(X3[0], X3[0])
    adj3 = [{j for j in range(56) if j != i and F(dot(X3[i], X3[j]), nrm3) == F(1, 3)} for i in range(56)]
    tets3 = [(a, b, c_, d_) for a in range(56) for b in adj3[a] if b > a for c_ in adj3[a] & adj3[b] if c_ > b
             for d_ in adj3[a] & adj3[b] & adj3[c_] if d_ > c_]
    dt = data['3_21_tetrahedra']
    S = set(dt['tetrahedron_free_set'])
    assert len(S) == floor(B8(4, 1)) == 16 and not any(set(q) <= S for q in tets3)
    col = dt['colouring']
    assert max(col) + 1 == 4 and not any(col[a] == col[b] == col[c_] == col[d_] for a, b, c_, d_ in tets3)
    print(f'  3_21: {len(tets3)} regular tetrahedra; a tetrahedron-free set of 16 and a 4-colouring with none monochromatic')
    k5 = [q + (e,) for q in tets3 for e in adj3[q[0]] & adj3[q[1]] & adj3[q[2]] & adj3[q[3]] if e > q[3]]
    col = data['3_21_5cliques']['colouring']
    assert len(k5) == 12096 and max(col) + 1 == 3 and not any(len({col[v] for v in q}) == 1 for q in k5)
    print(f'  3_21: {len(k5)} regular simplices with 5 vertices; a 3-colouring with none monochromatic, so 2 colours is exact')
    print(f'\nAll checks passed ({time.time() - t0:.1f}s).')
if __name__ == '__main__':
    main()
