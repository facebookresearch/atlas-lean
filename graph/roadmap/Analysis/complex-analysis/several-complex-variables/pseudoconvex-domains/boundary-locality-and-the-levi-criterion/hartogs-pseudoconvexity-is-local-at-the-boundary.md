# Hartogs pseudoconvexity is local at the boundary

A domain $U\subseteq\mathbb C^n$ is Hartogs pseudoconvex if and only if each $p\in\partial U$ has an open neighborhood $W$ for which $U\cap W$ is Hartogs pseudoconvex. For a possibly disconnected local intersection, this condition is understood on its components. No smoothness of the boundary is required.

Here Hartogs pseudoconvexity means admitting a continuous real-valued plurisubharmonic exhaustion: on every affine complex line its restriction is subharmonic where defined, and each strict sublevel set has compact closure in the domain.

## Depends on

- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md): for the sublevel sets of the exhaustion.
- [Is Plurisubharmonic](../../../../../AlgebraicGeometry/not-yet-classified/hermitian-local-chern-models/is-plurisubharmonic.md)

## Proof depends on

- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md): after localizing in $B(p,r)$, a point $z\in U\cap B(p,r/2)$ is nearer $p\in\partial U$ than it is to the outer sphere. The local and original boundary distances agree there. The negative logarithm of that distance is therefore plurisubharmonic in a collar of the boundary.
- [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md): for bounded $U$ its boundary is compact, so one may take a uniform collar width.
- [Max](../../../../potential-theory/subharmonic-functions/max.md): in the bounded case take the maximum of $-\log\operatorname{dist}(z,\partial U)$ and a constant chosen so the function is constant off the collar. The maximum preserves subharmonicity on complex lines; blow-up at the boundary gives an exhaustion.

## Expansion

Attach the boundary-distance characterization of Theorem 2.5.6, the intersection step referred to Exercise 2.5.6, and the unbounded case whose proof is posed as an exercise in Exercise 2.5.15.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=94), version 4.5 (December 9, 2026), §2.5, Lemma 2.5.7 and proof, pp. 94–95; Definition 2.5.3 and the boundary-distance characterization in Theorem 2.5.6, p. 92. The intersection step is referred to Exercise 2.5.6, p. 94, and the unbounded-domain step is posed as an exercise in Exercise 2.5.15, p. 95.
