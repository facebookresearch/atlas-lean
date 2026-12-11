# Boundary term for gradient and divergence energy

Let $u$ satisfy the interior Euler–Lagrange system for the gradient and divergence energy with real constants $\alpha,\beta$. Let variations $\eta$ vanish on the fixed part of $\partial\Omega$ and let $\Gamma$ be an open free boundary patch. With $\nu$ the **inward** unit normal, put

$$T=\alpha\,\partial_\nu u+\beta(\operatorname{div}u)\nu,\qquad \partial_\nu u=Du\,\nu.$$

For variations supported away from the rest of the boundary the remaining first variation is $-\int_\Gamma T\cdot\eta\,dS$. If the trace of $\eta$ is arbitrary on $\Gamma$, stationarity forces $T=0$ there.

## Depends on

- [Gradient and divergence energy of a vector field](gradient-and-divergence-energy-of-a-vector-field.md)
- [Is Outward Unit Normal](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md): the inward normal here is the negative of the linked outward unit normal.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on

- [Interior equation for gradient and divergence energy](interior-equation-for-gradient-and-divergence-energy.md): remove the bulk term only after imposing the interior equation.
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md): retain the boundary term this time and write the outward flux using the inward normal, introducing the minus sign.
- [Extension lemma for smooth functions](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): localize the arbitrary smooth boundary trace to the chosen free patch.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=322), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.2, Example 10.4.2(b), (10.4.15)–(10.4.16), p. 312; inward normal in (10.3.3), p. 307, and free portion (10.4.1)–(10.4.3), p. 310.
