# Crossing coordinates for the transverse Liouville density

Let $X$ be the universal cover of a closed connected smooth Riemannian surface of strictly
negative Gaussian curvature, with the lifted metric $g$. Write $SX$ for its unit tangent bundle
and $G_g$ for the space of unoriented geodesic lines, with the topology of unordered pairs of
distinct ideal endpoints. Let $q:SX\to G_g$ forget the origin and direction of a geodesic.
Write $\alpha$ for the canonical Liouville form on $SX$.

Fix a unit-speed geodesic line $a:\mathbb R\to X$ and a smooth unit normal $N$ along it.
For $s\in\mathbb R$ and $0<\theta<\pi$, set

$$
F(s,\theta)=\bigl(a(s),\cos\theta\,\dot a(s)+\sin\theta\,N(s)\bigr).
$$

Then $F$ parametrises a smooth transversal to the geodesic flow. The map $q\circ F$ is a
homeomorphism onto the open set of lines meeting $a$ transversely. It chooses the direction
with positive normal component at the crossing. In these coordinates,

$$
F^*\alpha=\cos\theta\,ds,\qquad
\tfrac12|F^*(d\alpha)|=\tfrac12\sin\theta\,ds\,d\theta.
$$

## Depends on

- [Unoriented lines and their ideal endpoints](../geodesic-x-ray-and-spectral-rigidity/geodesic-currents-on-a-surface.md)
- [Geodesic flow on the unit tangent bundle](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/is-unit-geodesic-flow.md)
- [Geodesic rays and lines](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/sphere-theorem/comparison-geometry/busemann-function-and-lines.md)
- [Sectional curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md), here Gaussian curvature on the tangent plane.
- [Canonical Liouville form](canonical-contact-structure-on-unit-tangent-bundle.md)
- [Pullback of differential forms and exterior differentiation](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/mapping-degree-by-integration/pullback-on-the-de-rham-complex.md)

## Proof depends on

- [Cartan–Hadamard theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/sphere-theorem/comparison-geometry/cartan-hadamard-theorem.md), for uniqueness of a segment between two crossings.
- [Smooth dependence of geodesics on initial data](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/maximal-geodesic-from-initial-data.md)
- [Return time to a transversal hypersurface](../../../../Dynamics/smooth-dynamics/period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md), in a flow chart near each crossing.
- [Implicit function theorem](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md), for smooth dependence of the joining segment on both endpoints.
- [Metric compatibility and zero torsion](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/canonical-connection-laws.md) and [the Jacobi equation for a geodesic variation](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/finite-geodesic-variations/variation-field.md), for convexity of squared distance along rays.
- [Invariance of domain](../../../../Topology/general-topology/invariance-of-domain/invariance-of-domain-charted-space.md), for openness in the endpoint topology.

## Expansion

Check the angular convention for unoriented lines against the source, including the factor of one half in the transverse density.

## Sources

- J.-P. Otal, *Le spectre marqué des longueurs des surfaces à courbure négative*, Ann. of Math. (2) **131** (1990), no. 1, pp. 151–162 (not read; unverified), for Liouville measure in crossing coordinates.
- G. P. Paternain, *Geodesic Flows*, Progress in Mathematics **180**, Birkhäuser, 1999, §1.3 (not read; unverified), for the canonical form.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999 (not read; unverified), for the topology at infinity.
