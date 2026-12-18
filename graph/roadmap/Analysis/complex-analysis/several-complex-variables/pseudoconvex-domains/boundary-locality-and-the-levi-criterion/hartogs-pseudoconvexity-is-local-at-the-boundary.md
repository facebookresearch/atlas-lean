# Hartogs pseudoconvexity is local at the boundary

A domain $U\subseteq\mathbb C^n$ is Hartogs pseudoconvex if and only if each $p\in\partial U$ has an open neighborhood $W$ for which $U\cap W$ is Hartogs pseudoconvex. For a possibly disconnected local intersection, this condition is understood on its components. No smoothness of the boundary is required.

Here Hartogs pseudoconvexity means admitting a continuous real-valued plurisubharmonic exhaustion: on every affine complex line its restriction is subharmonic where defined, and each strict sublevel set has compact closure in the domain.

## Depends on

- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md): for the sublevel sets of the exhaustion.
- [Is Plurisubharmonic](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/hermitian-line-bundles-on-arithmetic-models/hermitian-local-chern-models/is-plurisubharmonic.md)

## Proof depends on

- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md): the boundary distance is continuous; in the inner half-ball it agrees with the distance to the local boundary, since the outer sphere is farther away. Plurisubharmonicity of its negative logarithm comes from Theorem 2.5.6 applied locally, not from the Lipschitz estimate.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): for bounded $U$ the boundary is closed and bounded, hence compact.
- [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md): a finite collection of the smaller boundary neighborhoods then gives a uniform collar width.
- [Max](../../../../potential-theory/subharmonic-functions/max.md): in the bounded case take the maximum of $-\log\operatorname{dist}(z,\partial U)$ and a constant chosen so the function is constant off the collar. The maximum preserves subharmonicity on complex lines; blow-up at the boundary gives an exhaustion.

## Expansion

Attach Theorem 2.5.6 for proper domains, the localization by ball intersection used on p. 95 (componentwise intersection is posed as an exercise in Exercise 2.5.6), and the unbounded-case proof posed as an exercise in Exercise 2.5.15; for the empty-boundary case use Example 2.5.5.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=94), version 4.5 (December 9, 2026), §2.5, Lemma 2.5.7 and proof, pp. 94–95; Definition 2.5.3 and the boundary-distance characterization in Theorem 2.5.6, p. 92. Example 2.5.5, p. 92, treats the whole space. The componentwise intersection step is posed as an exercise in Exercise 2.5.6, p. 94, and the unbounded-domain proof is posed as an exercise in Exercise 2.5.15, p. 95.
