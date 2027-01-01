# Invariant collision probability of a convex planar billiard

Let $B\subset\mathbb R^2$ be a nonempty bounded convex open table with piecewise $C^\infty$ boundary of length $L$. On the collision cylinder $\Sigma=(\mathbb R/L\mathbb Z)\times(0,\pi)$ use boundary arclength $s$ and the outgoing angle $\theta$ measured into the table from the positively oriented tangent. Give $\Sigma$ its Borel sets and the measure

$$
d\mu(s,\theta)=\frac{\sin\theta}{2L}\,ds\,d\theta,
$$

where $ds$ is length over one period and $d\theta$ is Lebesgue measure on $(0,\pi)$.

Then $\mu$ is a probability. The collision map $T$ is defined $\mu$-almost everywhere and preserves $\mu$: for each Borel set $A\subseteq\Sigma$ the set of regular flights whose returned state belongs to $A$ has measure $\mu(A)$. States based at a corner or returning to one are omitted from the domain.

## Depends on

- [Boundary return map of a convex planar billiard](boundary-return-map-of-a-convex-billiard.md), for the section and the map on regular flights.
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md), for the measurable sets on the cylinder.
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md), for each coordinate in an arclength chart.
- [Product measure by vertical sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md), for $ds\,d\theta$.
- [Integrating against a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md), for the meaning of the sine density.
- [Transporting a measure exactly](../../ergodic-theory/ergodic-theorems-and-averages/measure-preserving-transformations/transporting-a-measure-exactly.md), for preservation, with the source restricted to the full-measure domain.

## Proof depends on

- [Change of variables on an injective differentiable image](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md), for the Jacobian on regular flight charts.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=13), PDF of 20 February 2010, §2.5, pp. 12–14, in particular Proposition 2.8 on pp. 13–14 for almost-everywhere definition and invariance. The formula uses arclength of period $L$ and total mass one instead of the notes' unnormalized measure with boundary parameter of period $2\pi$.
