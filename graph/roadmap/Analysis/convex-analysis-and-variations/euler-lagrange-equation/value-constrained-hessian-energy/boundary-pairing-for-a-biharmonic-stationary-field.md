# Boundary pairing for a biharmonic field

Let $u$ be smooth up to the smooth boundary of a bounded domain $\Omega\subset\mathbb R^n$ and satisfy $\Delta^2u=0$ in $\Omega$. Use the inward unit normal $\nu$. If a smooth variation $\eta$ is supported away from the boundary outside a relatively open patch $\Gamma\subset\partial\Omega$, the first variation of the squared Hessian energy is

$$\delta\Phi[u;\eta]=\int_\Gamma\left[-(D^2u\,\nu)\cdot\nabla\eta+(\partial_\nu\Delta u)\eta\right]dS.$$

Both the value and the gradient of the variation appear before any trace condition is imposed.

## Depends on

- [Squared Hessian energy of a scalar field](squared-hessian-energy-of-a-scalar-field.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Is Outward Unit Normal](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md): use the negative of the linked outward unit normal for both terms.
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on

- [Biharmonic equation from the full Hessian energy](biharmonic-equation-from-the-full-hessian-energy.md): the bulk term vanishes under the stated biharmonicity hypothesis.
- [Stokes’ theorem for a smooth manifold with boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): apply Stokes first to $\sum_{ij}u_{ij}\eta_j$ as a flux in index $i$ (sum over $j$ for each $i$), then to $\eta\nabla\Delta u$. Their signs reverse on passing to the inward normal.
- [Symmetry of the Hessian](../../../real-functions/multivariable-calculus/hessian-matrix/hessian-matrix-symmetric.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=326), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.5, Example 10.4.6, boundary pairing (10.4.35) after the interior equation (10.4.34), p. 316; inward normal in (10.3.3), p. 307.
