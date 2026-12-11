# When constants survive the homogeneous mixed problem

Let $D$ be a connected bounded smooth domain with Dirichlet portion $\Gamma_-$ and Robin portion $\Gamma_+$. Let $c\ge0$ in $D$ and $\alpha\ge0$ on $\Gamma_+$ be continuous. Consider smooth real solutions of $\Delta u-cu=0$, $u=0$ on $\Gamma_-$ and $\partial_\nu u-\alpha u=0$ on $\Gamma_+$, with the inward unit normal $\nu$. Every such solution is constant. A nonzero constant is possible exactly when $\Gamma_-$ is empty, $c\equiv0$ and $\alpha\equiv0$. Outside that case any two solutions with the same inhomogeneous data coincide.

## Depends on

- [Has Smooth Boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): use the negative of the linked outward normal derivative.

## Proof depends on

- [Energy identity with inward Robin and Dirichlet data](energy-identity-with-inward-robin-and-dirichlet-data.md): homogeneous data remove the linear boundary terms. With nonnegative coefficients, each remaining energy integral is nonnegative.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): zero energy makes the squared gradient vanish almost everywhere; for a smooth solution it vanishes throughout the interior.
- [Poincaré–Wirtinger inequality on bounded connected C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-wirtinger-inequality-on-domains.md): on a connected domain, zero gradient implies equality with a single constant, the spatial mean. Test that constant in the equation and in each boundary condition.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=260), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.1.1, the homogeneous energy argument (7.1.4)–(7.1.5) and the uniqueness part of Theorem 7.1.1, pp. 249–250.
