# Hartogs pseudoconvexity is local at the boundary

A domain $U\subseteq\mathbb C^n$ is Hartogs pseudoconvex if and only if each $p\in\partial U$ has an open neighborhood $W$ for which $U\cap W$ is Hartogs pseudoconvex. For a possibly disconnected local intersection, this condition is understood on its components. No smoothness of the boundary is required.

Here Hartogs pseudoconvexity means admitting a continuous real-valued plurisubharmonic exhaustion: on every affine complex line its restriction is subharmonic where defined, and each strict sublevel set has compact closure in the domain.

## Depends on

- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md): for the sublevel sets of the exhaustion.
- [Is Plurisubharmonic](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/model-metrics-and-local-chern-currents/hermitian-local-chern-models/is-plurisubharmonic.md)
- [Hartogs pseudoconvexity by a continuous exhaustion](../complete-reinhardt-domains/hartogs-pseudoconvexity.md)

## Proof depends on

- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md): the boundary distance is continuous; in the inner half-ball it agrees with the distance to the local boundary, since the outer sphere is farther away. Plurisubharmonicity of its negative logarithm comes from Theorem 2.5.6 applied locally, not from the Lipschitz estimate.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): for bounded $U$ the boundary is closed and bounded, hence compact.
- [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md): a finite collection of the smaller boundary neighborhoods then gives a uniform collar width.
- [Max](../../../../potential-theory/subharmonic-functions/max.md): in the bounded case take the maximum of $-\log\operatorname{dist}(z,\partial U)$ and a constant chosen so the function is constant off the collar. The maximum preserves subharmonicity on complex lines; blow-up at the boundary gives an exhaustion.
- [Hull tested by plurisubharmonic functions on an open set](../analytic-discs-and-boundary-distance/plurisubharmonic-hull.md)
- [A continuous plurisubharmonic exhaustion controls plurisubharmonic hulls](../analytic-discs-and-boundary-distance/exhaustion-controls-hulls.md)
- [A plurisubharmonic negative logarithmic boundary distance yields an exhaustion](../analytic-discs-and-boundary-distance/boundary-distance-gives-exhaustion.md)
- [Radial exhaustions on the unit ball and on complex space](../radial-exhaustions-on-the-unit-ball-and-on-complex-space.md): the whole-space case.

## Expansion

Complete the proper-domain boundary-distance criterion of Theorem 2.5.6 by deriving plurisubharmonicity of negative log boundary distance from Hartogs pseudoconvexity. After hull compactness, attach the analytic-disc continuity principle (Theorem 2.5.2, pp. 90–91), including holomorphic pullback of plurisubharmonic functions (Corollary 2.4.11) and the maximum principle for functions upper semicontinuous on a closed disc and subharmonic on its interior. For Theorem 2.5.6(iv) to (i), pp. 92–93, justify harmonic comparison on discs, the reduction to majorants harmonic on a neighborhood of the closed disc (Exercise 2.4.13), and representation of a harmonic function on a disc as the real part of a holomorphic function there. Justify the subharmonicity on each affine complex line of the continuous supremum, over all unit directions, of the negative logarithms of the directional disc radii; the line test then gives plurisubharmonicity.

Justify the reduction on p. 95 from an arbitrary open neighborhood $W$ of a boundary point $p$ to an open Euclidean ball centered at $p$ and contained in $W$. This uses Hartogs pseudoconvexity of balls (Example 2.5.4, p. 92, after translation and rescaling) and the result that every connected component of the intersection of two Hartogs pseudoconvex domains is Hartogs pseudoconvex (Exercise 2.5.6, p. 94). Establish the local-to-global implication for unbounded domains with nonempty boundary (Exercise 2.5.15, p. 95), including the nested-union step indicated by Exercise 2.5.9, p. 94.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=94), version 4.5 (December 9, 2026), §2.5, Lemma 2.5.7 and proof, pp. 94–95; Definition 2.5.3 and the boundary-distance characterization in Theorem 2.5.6, p. 92. Example 2.5.5, p. 92, treats the whole space. The componentwise intersection step is posed as an exercise in Exercise 2.5.6, p. 94, and the unbounded-domain proof is posed as an exercise in Exercise 2.5.15, p. 95.
