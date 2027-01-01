# Integral scales of a lattice cone over a point or segment

Let $m\in\{1,2\}$ and take linearly independent $d_1,\ldots,d_m\in\mathbb Z^2$
(over $\mathbb R$). Set $T=\operatorname{conv}\{0,d_1,\ldots,d_m\}$ and let $g$
be the positive gcd of the absolute values of all $2m$ coordinates of the $d_i$.
For $a\in\mathbb R^2$ and $0\le t\le1$,

$$
a+tT\text{ is a lattice polytope}
\quad\Longleftrightarrow\quad
a\in\mathbb Z^2\ \text{ and }\ t=j/g\text{ for an integer }0\le j\le g.
$$

For such a scale the complementary scale is $(g-j)/g$.

## Depends on

- [Lattice polytopes](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/lattice-polytope.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)

## Proof depends on

- [Extreme points of a convex hull lie in the generating set](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/extreme-points-of-convex-hull-lie-in-generating-set.md): the extreme points of a lattice polytope have integral coordinates.
- Bézout's identity for pairs of integers (Mathlib, `Int.gcd_eq_gcd_ab`), iterated over the coordinates.

## Expansion

Handle $t=0$ before using the distinct vertices. Deduce integrality of $tg$ from an
integer linear combination even if some coordinates vanish.

## Sources

For the cone criterion see S. Gao and A. G. B. Lauder, *Decomposition of Polytopes
and Polynomials*, arXiv:math/0012099v1, §3, Theorem 7, p. 8.

Mathlib: [integer Bézout identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/GCD.lean#L171-L174).
