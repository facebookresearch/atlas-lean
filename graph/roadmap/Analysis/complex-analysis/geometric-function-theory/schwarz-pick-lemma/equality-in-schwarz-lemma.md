# Rigidity in the Schwarz lemma

Let $f$ be a holomorphic self-map of the open unit disc, fixing zero. If $|f^{\prime}(0)|=1$ or if $|f(w)|=|w|$ for some nonzero point $w$ of the disc, then $f(z)=\lambda z$ throughout the disc for one scalar $\lambda$ of modulus one.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take the scalar field to be $\mathbb C$.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): on the complex line the norm is the modulus.
- [Circle in the plane](../../../../Geometry/euclidean-geometry/circles-and-conics/apollonian-circle-packings/plane-circle.md): the multiplier lies on the circle of radius one about zero.

## Proof depends on

- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/isolated-singularities/differentiable-on-iterate-dslope.md): the Taylor series at zero has no constant term, so dividing out one power gives a holomorphic quotient $g$ with $g(0)=f^{\prime}(0)$.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the continuous modulus of the divided difference attains its maximum on each smaller closed disc, which is compact by the [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md).
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): on each smaller circle of radius $r$, $|g|\le 1/r$. Compactness of the closed disc and the maximum principle give this bound inside; taking $r$ up to one yields $|g|\le1$. Interior equality forces $g$ to be constant.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=86), version 1.10 (November 5, 2026), §3.5.1, Lemma 3.5.1 equality clause, pp. 86–87.

## Related topics

- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](schwarz-lemma.md)
