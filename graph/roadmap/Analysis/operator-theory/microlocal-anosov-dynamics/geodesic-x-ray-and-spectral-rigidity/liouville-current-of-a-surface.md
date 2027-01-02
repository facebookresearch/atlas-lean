# The Liouville current of a negatively curved surface

Let $(M,g)$ be a closed connected smooth Riemannian surface with strictly negative Gaussian curvature. Write $X$ for its universal cover with the lifted metric, $SX$ for the unit tangent bundle and $G_g$ for the space of unoriented geodesic lines in $X$. The map $q:SX\to G_g$ sends a unit vector to the line it determines, forgetting the direction and the choice of origin. For the bundle projection $\pi:SX\to X$, let $\alpha_v(\xi)=g(v,d\pi_v\xi)$ be the canonical Liouville form.

There is a unique geodesic current $L_g$, the **Liouville current**, with the following normalisation. On every smooth local transversal $T\subset SX$ to the geodesic flow for which $q|_T$ is a homeomorphism onto an open subset of $G_g$, each Borel set $A\subset T$ satisfies

$$
L_g(q(A))=\frac12\int_A |d\alpha|_T.
$$

Here $|d\alpha|_T$ denotes the density of the restriction of $d\alpha$ to $T$. The transversal represents just one of the two directions on each line in its image.

## Depends on

- [Geodesic currents on a negatively curved surface](geodesic-currents-on-a-surface.md).
- [Geodesic flow on the unit tangent bundle](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/is-unit-geodesic-flow.md).
- [The canonical Liouville form](../anosov-and-contact-flows/canonical-contact-structure-on-unit-tangent-bundle.md).
- [Transversality of the flow curves to $T$](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/transversality-to-a-submanifold.md).
- [Exterior derivative of a differential form](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/manifold-differential-forms/exterior-derivative.md).

## Proof depends on

- [Contact and Reeb properties of the Liouville form](../anosov-and-contact-flows/geodesic-vector-field-is-reeb-field.md): invariance and vanishing of the contraction of $d\alpha$ with the geodesic vector field.
- [Cartan–Hadamard theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/sphere-theorem/comparison-geometry/cartan-hadamard-theorem.md): uniqueness of geodesic segments in the cover.
- [Maximal geodesics and smooth dependence on initial data](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/maximal-geodesic-from-initial-data.md).
- [Compact-set and sequence criteria for proper actions](../../../../Topology/topological-groups/proper-and-properly-discontinuous-group-actions/tfae-proper-smul.md) for the action by time shifts and velocity reversal.
- [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md) for flow coordinates near a transversal.
- [Chain rule on manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/chain-rule-on-manifolds/chain-rule-for-the-derivative.md) for changes of section with variable travel time.
- [Pullback and exterior differentiation](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/mapping-degree-by-integration/pullback-on-the-de-rham-complex.md) for the flow, velocity reversal and lifted deck transformations.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md) for the absolute Jacobian on overlaps.
- [Countable subcovers of open covers of Lindelöf sets](../../../../Topology/compactness/countable-subcovers-of-lindel-f-sets/extracting-a-countable-family-from-an-open-cover.md).
- [Regularity of locally finite Borel measures on σ-compact metrizable spaces](../../../../MeasureTheory/measures/regular-measures/outer-regularity-of-lebesgue-measure/of-sigma-compact-space-of-is-locally-finite-measure.md).

## Sources

- J.-P. Otal, *Le spectre marqué des longueurs des surfaces à courbure négative*, Ann. of Math. (2) 131 (1990), no. 1, 151–162, [DOI: 10.2307/1971511](https://doi.org/10.2307/1971511).
