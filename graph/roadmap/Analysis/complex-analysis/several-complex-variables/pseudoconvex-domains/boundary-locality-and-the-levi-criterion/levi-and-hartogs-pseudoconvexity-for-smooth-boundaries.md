# Levi and Hartogs pseudoconvexity agree for a smooth boundary

Let $U\subseteq\mathbb C^n$ be a domain with smooth boundary. Then $U$ has a continuous plurisubharmonic exhaustion if and only if the boundary is Levi pseudoconvex everywhere. Explicitly, choose a smooth real defining function $r$ near a boundary point $p$, with $U$ on its negative side and $dr(p)\ne0$. The Levi condition is

$$\sum_{j,k}\overline{c_j}\, r_{\bar z_j z_k}(p)c_k\ge0\quad\text{whenever}\quad\sum_k r_{z_k}(p)c_k=0.$$

This is nonnegativity on complex **tangents**, not on all vectors and not strict positivity. In the exhaustion condition, every strict sublevel set has compact closure in $U$.

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md): compact sublevel sets in the exhaustion.
- [Has Smooth Boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Complex Hessian](../../complex-hessian/complex-hessian.md): the linked matrix places the holomorphic derivative in the row; its transpose has the barred-row convention used here.
- [Is Plurisubharmonic](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/hermitian-line-bundles-on-arithmetic-models/hermitian-local-chern-models/is-plurisubharmonic.md)

## Proof depends on

- [A logarithmic plurisubharmonic barrier in boundary graph coordinates](logarithmic-barrier-in-boundary-graph-coordinates.md): for Levi-pseudoconvex boundary the barrier controls approach to the original boundary near each point. To obtain an exhaustion of the intersection with a small ball one must also control approach to the ball’s boundary.
- [Hartogs pseudoconvexity is local at the boundary](hartogs-pseudoconvexity-is-local-at-the-boundary.md): local Hartogs pseudoconvexity at every boundary point implies the global property. Conversely a negative Levi direction yields, in boundary normal coordinates, analytic discs whose centers approach the boundary while their boundary circles remain relatively compact in the domain. This contradicts the disc criterion for a Hartogs-pseudoconvex domain.

## Expansion

Attach the negative-Levi normal coordinates and disc criterion (Theorems 2.3.11 and 2.5.6), and the local exhaustion on the ball intersection at the end of the converse, distinguishing its artificial boundary from the original one.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=94), version 4.5 (December 9, 2026), §2.5, Theorem 2.5.8 and proof, pp. 96–98, using Theorem 2.5.6 and Lemma 2.5.7, pp. 92–95; the Levi form and orientation convention are in §2.3. The localization of the exhaustion to the intersection with a small ball is concluded on p. 98.
