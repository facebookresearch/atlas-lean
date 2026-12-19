# A plurisubharmonic negative logarithmic boundary distance yields an exhaustion

Let $U\subsetneq\mathbb C^n$ be a domain and $\rho(z)=\inf_{q\in\partial U}\|z-q\|$. If $-\log\rho$ is plurisubharmonic in $U$, then $U$ admits a continuous real plurisubharmonic exhaustion: its strict sublevel sets have compact closure in $U$. For bounded $U$ one can take $-\log\rho$ itself; for unbounded $U$ the function $z\mapsto\max\{-\log\rho(z),\|z\|^2\}$ works.

All distances use the Euclidean norm $\|z\|=(\sum_{j=1}^n|z_j|^2)^{1/2}$; $\rho(z)$ is the infimum of $\|z-w\|$ over the nonempty boundary.

## Depends on

- [Is Plurisubharmonic](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/hermitian-local-chern-models/is-plurisubharmonic.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Real logarithm](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Compact space](../../../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md): the distance to the boundary is continuous.
- [The distance to a nonempty set vanishes exactly on its closure](../../../../../Topology/metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md): it is positive at an interior point and zero on the boundary.
- [Max](../../../../potential-theory/subharmonic-functions/max.md): on each complex-line slice the maximum preserves continuous subharmonicity.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): the norm term bounds the sublevels in the unbounded case and the distance term keeps their closures away from the boundary.
- [The squared Euclidean norm is a plurisubharmonic exhaustion of ℂⁿ](squared-euclidean-norm-exhaustion.md)

## Expansion


The squared Euclidean norm supplies the continuous plurisubharmonic term in the maximum from Theorem 2.5.6(i) ⇒ (ii), p. 92. Complete the unbounded-domain argument by showing that the two strict inequalities defining a sublevel of the maximum bound it in norm and keep its closure away from the boundary.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.5, Theorem 2.5.6, p. 92. Definition 2.5.3 and Example 2.5.5 on the same page. The norm convention is on p. 13 and the boundary-distance footnote is on p. 95.
