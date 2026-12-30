# The Liouville current of a negatively curved surface

Let $(M,g)$ be a closed connected smooth Riemannian surface with strictly negative Gaussian curvature. Write $X$ for its universal cover with the lifted metric, $SX$ for the unit tangent bundle and $G_g$ for the space of unoriented geodesic lines in $X$. The map $q:SX\to G_g$ sends a unit vector to the line it determines, forgetting the direction and the choice of origin. For the bundle projection $\pi:SX\to X$, let $\alpha_v(\xi)=g(v,d\pi_v\xi)$ be the canonical Liouville form.

There is a unique geodesic current $L_g$, the **Liouville current**, with the following normalisation. On every smooth local transversal $T\subset SX$ to the geodesic flow for which $q|_T$ is a homeomorphism onto an open subset of $G_g$, each Borel set $A\subset T$ satisfies

$$
L_g(q(A))=\frac12\int_A |d\alpha|_T.
$$

Here $|d\alpha|_T$ denotes the density of the restriction of $d\alpha$ to $T$. The transversal represents just one of the two directions on each line in its image.

## Expansion

- Local transversal charts for the space of unoriented geodesics.
- Invariance of the transverse density under changes of section and reversal of velocity.
- Deck invariance and local finiteness of the resulting measure.

## Depends on

- [Geodesic currents on a negatively curved surface](geodesic-currents-on-a-surface.md).
- [Geodesic flow on the unit tangent bundle](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/is-unit-geodesic-flow.md).
- [The canonical Liouville form](../anosov-and-contact-flows/canonical-contact-structure-on-unit-tangent-bundle.md).

## Proof depends on

- [Contact and Reeb properties of the Liouville form](../anosov-and-contact-flows/geodesic-vector-field-is-reeb-field.md): invariance and vanishing of the contraction of $d\alpha$ with the geodesic vector field.
- [Cartan–Hadamard theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/sphere-theorem/comparison-geometry/cartan-hadamard-theorem.md): uniqueness of geodesic segments in the cover.

## Sources

- J.-P. Otal, *Le spectre marqué des longueurs des surfaces à courbure négative*, Ann. of Math. (2) 131 (1990), no. 1, 151–162, [DOI: 10.2307/1971511](https://doi.org/10.2307/1971511).
