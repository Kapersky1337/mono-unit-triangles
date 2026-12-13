# Monochromatic equilateral triangles and regular simplices in low dimensions

Zeel Patel, December 2026

**Every 7-coloring of R^8 contains a monochromatic unit equilateral triangle.** So does every 3-coloring of
R^5, every 4-coloring of R^6, every 5-coloring of R^7, and every 69-coloring of R^24.

The classical bound, from the regular simplex (Erdős, Graham, Montgomery, Rothschild, Spencer and Straus,
1973), needs dimension 2c for c colors: 6, 8, 10, 14 and 138 for these cases. As far as I can tell nothing
better was known for any c >= 3. Gasarch, Gezalyan and Parker list this as open in their 2025 SIGACT News
column (Section 9 and Open Problem 9.1, which also asks for easier proofs).

The same argument also gives new bounds for regular tetrahedra and larger regular simplices (below).

A six-page write-up is in [note.pdf](note.pdf). The verifier uses only the Python standard library and
exact rational arithmetic, and runs in about 30 seconds:

    python3 verify_triangles.py

## The results

| dimension n | 5 | 6 | 7 | 8 | 20 | 21 | 22 | 23 | 24 |
|---|---|---|---|---|---|---|---|---|---|
| every c-coloring of R^n has a monochromatic unit triangle, for c up to | 3 | 4 | 5 | 7 | 11 | 15 | 24 | 38 | 69 |
| simplex bound for the same c | 6 | 8 | 10 | 14 | 22 | 30 | 48 | 76 | 138 |
| witness | 1_21 | 2_21 | 3_21 | E8 roots (4_21) | Leech sections | | | | Leech |

The witnesses are the four Gosset polytopes k_21 (16, 27, 56 and 240 points) and the minimal vectors of the
Leech lattice (196560 points) and of its sections, the laminated lattices of dimension 20 to 23. (The
19-dimensional section gives only 8 colors, which the simplex already gives in R^16.)

## The E8 proof

Take the 240 roots of E8 (norm 2). Two roots are at distance sqrt(2) exactly when their inner product is 1,
so a unit triangle (side sqrt(2) here) is three roots with pairwise inner product 1. Let I be a set of roots
with no such triangle.

1. Fix v in I. The roots w in I with v.w = 1 have pairwise inner products 0 or -1, never 1. Their projections
   w - v/2 have norm 3/2 and pairwise inner products at most -1/2, and |sum (w - v/2)|^2 >= 0 gives
   3m/2 - m(m-1)/2 >= 0, so there are at most m = 4 of them.
2. Add up (v.w)^2 + v.w over all ordered pairs v, w in I. The term is 6 for w = v, 2 for v.w = 1, 0 for
   v.w = 0 or -1, and 2 for w = -v. So the sum is at most |I| (6 + 4*2 + 2) = 16 |I|.
3. The same sum equals ||sum_v v v^T||^2 + |sum_v v|^2, which is at least (trace)^2 / 8 = (2|I|)^2 / 8.
4. So |I|^2 / 2 <= 16 |I|, and |I| <= 32. In 7 colors one color has at least 240/7 > 34 roots, hence a
   triangle.

The 32 is exact. Two "frames" (8 pairwise orthogonal lines each) make a triangle-free set of 32 roots, and the
120 lines of E8 split into 15 frames, so pairing frames gives an 8-coloring of the roots with no
monochromatic triangle. Beating 7 colors in R^8 needs a different point set.

## The general lemma

All the bounds come from one lemma: a triangle-free subset of a spherical point set has few neighbours of
each of its points, and then a single polynomial with nonnegative Gegenbauer coefficients (Delsarte,
Goethals and Seidel) bounds its size. For the Leech lattice the polynomial is
p(t) = t (t - 1/4) (t + 1/4) (t + 1/2), which gives at most 3n(n+2)(n+9)/(46 - n) points for the
n-dimensional sections, 2808 out of 196560 for n = 24.

For the 5-demicube there is also a proof by Ramsey's theorem: its 16 points are at distance sqrt(2) or 2, no
three are pairwise at distance 2, so R(3,3) = 6 puts a triangle in any 6 of them, and 3 colors on 16 points
leave one color with 6.

## Regular simplices

A set with no regular simplex on m vertices meets the neighbourhood of each of its points in a set with no
regular simplex on m - 1 vertices, inside the link of that point. So the cap in the lemma can be computed one
level down, and the whole thing runs recursively: for E8 the links are 3_21, 2_21, 1_21, ..., and for the
Leech lattice the links have inner products that a three-line integrality argument pins down. Every
c-coloring of R^n contains a monochromatic unit regular simplex with m vertices for

| m (vertices) | (n, c) | simplex bound needs |
|---|---|---|
| 4 (tetrahedron) | (7, 3), (8, 4), (20, 7), (21, 9), (22, 14), (23, 22), (24, 41) | 9, 12, 21, 27, 42, 66, 123 |
| 5 | (7, 2), (22, 8), (23, 12), (24, 22) | 8, 32, 48, 88 |
| 6 | (8, 2), (23, 7), (24, 12) | 10, 35, 60 |
| 7 | (23, 4), (24, 8) | 24, 48 |
| 8 | (24, 5) | 35 |

For tetrahedra in E8: the link of a root is 3_21, where a triangle-free set has at most 10 points, so a root
in a tetrahedron-free set I has at most 10 neighbours in I, and the E8 polynomial gives |I| <= 16 + 4*10 = 56,
less than 240/4. Grouping the 15 frames in threes 5-colors the roots with no monochromatic tetrahedron, so 4
is exact for E8. In the same way every 2-coloring of the E8 roots has a monochromatic regular simplex with six
vertices (at most 112 roots avoid one), and five frames per color show that 3 colors suffice.

## Files

| file | what it is |
|---|---|
| [note.pdf](note.pdf), [note.tex](note.tex) | the write-up |
| [verify_triangles.py](verify_triangles.py) | builds every point set (the Leech vectors from the Golay code), checks inner products, local caps, link inner products, every polynomial certificate in every recursion, section sizes, and the sharpness examples |
| [verify_triangles.log](verify_triangles.log) | output of the verifier |
| [colorings.json](colorings.json) | coordinates, a largest triangle-free set, and a coloring with one more color for 1_21, 2_21 and 3_21; for 3_21 also a tetrahedron-free set of 16 points, a 4-coloring with no monochromatic tetrahedron, and a 3-coloring with no monochromatic 5-vertex simplex |

## Related

The same polytope 3_21 shows that every 3-coloring of R^7 contains a monochromatic unit square:
[mono-unit-squares](https://github.com/Kapersky1337/mono-unit-squares).

The search and verification code was written with AI coding tools. Every bound has a short proof in the
note, and the verifier checks every number.
