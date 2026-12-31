# Bound for the consecutive reflections near a vertex

Let $v_0, v_1, v_2 \in \mathbb{C}$ be affinely independent, with indices modulo $3$, and let $Q$ be the open interior of the
triangle with these vertices. Let $v$ be a vertex and let $\alpha \in (0, \pi)$ be the interior angle of the triangle at $v$.

**Theorem.** Let $(t_n, p_n, j_n, d_n)_{n \in I}$ be a [billiard chain](billiard-chain-in-a-triangle.md) in $Q$, and let $k \ge 1$ be such that
the collisions with the indices $m + 1, \dots, m + k \in I$ all lie on the two sides that end at $v$. Then $(k - 1) \alpha < \pi$; that is,
$k \le \lceil \pi / \alpha \rceil$.

## Depends on

- [Billiard chain in a triangle](billiard-chain-in-a-triangle.md), including the strictly increasing times, open sides and the requirement that each open leg lies in $Q$
- [Affine independence](../../../LinearAlgebra/affine-spaces/affine-independence/vanishing-affine-relations.md) of the three vertices
- [The angle of three points](../../../Geometry/euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-at-a-point/the-angle-of-three-points.md), for the interior angle at $v$
- [Natural-valued floor and ceiling](../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md), for the rounding of $\pi/\alpha$

## Proof depends on

- [First exit from a triangle and reflection at a side](first-exit-and-reflection.md), for the nonparallel arrival at the next open side, which forces the two incident sides to alternate
- [Unfolding a billiard chain into a straight line](unfolding-a-billiard-chain.md), starting at the first collision in the block
- [The affine isometry reflecting in a subspace](../../../Geometry/euclidean-geometry/distances-and-projections/reflections-in-affine-subspaces/the-affine-isometry-reflecting-in-a-subspace.md)
- [Fixed points of an affine reflection](../../../Geometry/euclidean-geometry/distances-and-projections/reflections-in-affine-subspaces/fixed-points-of-an-affine-reflection.md), for the vertex shared by the two sides
- [Congruent point families have matching angles](../../../Geometry/euclidean-geometry/triangle-geometry/sides-and-angles/triangle-congruence/angles-of-congruent-point-families.md), for the angle $\alpha$ between successive unfolded rays
- [Angular span of rays met in order by a line](angular-span-of-rays-met-in-order-by-a-line.md), for the strict bound on the sum of the $k-1$ angles when $k\ge 2$

## Expansion

- Identify the section and page of the wedge bound in the book below and check the hypotheses and rounding, including the case when $\pi/\alpha$ is an integer.

## Sources

- Serge Tabachnikov, *Geometry and Billiards*, Student Mathematical Library 30, American Mathematical Society, 2005
  ([doi:10.1090/stml/030](https://doi.org/10.1090/stml/030)),
  for the bound $\lceil \pi / \alpha \rceil$ on the number of reflections in a wedge of angle $\alpha$ (not read; unverified).
