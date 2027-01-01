# Green identity for the Dirichlet eigenfunction variation

In the smooth variation of a simple real Dirichlet eigenpair, let $w$ be the fixed-spatial-point derivative of the eigenfunction and $h\nu$ the boundary velocity, with $\nu$ inward. Then

$$\int_\Omega u(\Delta+\lambda)w\,dx=-\int_{\partial\Omega} h\,|\partial_\nu u|^2\,dS.$$

Here $u$ is the eigenfunction on the unperturbed domain, and $dS$ is surface area on that domain's boundary.

## Depends on

- [Linearization of a moving Dirichlet eigenpair](linearization-of-a-moving-dirichlet-eigenpair.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Inward normal boundary displacement](inward-normal-boundary-displacement.md)
- [Dirichlet spectrum of an open set](../../../p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): the sign convention is inward.
- [Euclidean Volume](../../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Surface measure on the boundary](../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Linearization of a moving Dirichlet eigenpair](linearization-of-a-moving-dirichlet-eigenpair.md)
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md): apply the scalar divergence theorem to $u\nabla w-w\nabla u$ with outward normal $-\nu$; the term containing the trace of $u$ vanishes.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): in one spatial dimension the divergence identity is integration of a derivative on an interval.
- [Product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=373), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.4, proof of Theorem 13.1.8, (13.1.10)–(13.1.12), p. 363.
