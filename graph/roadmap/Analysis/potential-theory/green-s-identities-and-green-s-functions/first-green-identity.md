# Green's first identity

Let $U\subset\mathbb R^n$ be bounded and open, with $C^1$ boundary. Write $\nu$ for its outward unit normal, $\partial_\nu v=\nabla v\cdot\nu$ for the normal derivative, and $dS$ for surface measure. For real-valued $u,v\in C^2(\overline U)$,

$$
\int_U \bigl(\nabla u\cdot\nabla v+u\,\Delta v\bigr)\,dx
=\int_{\partial U}u\,\partial_\nu v\,dS.
$$

## Depends on

- [Domain with $C^k$ boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Continuous derivatives up to the boundary](differentiability-up-to-the-boundary.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Is Outward Unit Normal](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [A Fréchet derivative given by a dot product is a gradient](../../real-functions/multivariable-calculus/gradient/has-gradient-at-of-lp.md)

## Proof depends on

- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md) — the Gauss divergence theorem in item 1, for dimensions at least two.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md) — the flux formula on an interval in dimension one.

## Expansion

Attach the passage from interval fluxes to the boundary of a bounded $C^1$ open set in dimension one in Hunter's divergence theorem (Theorem 1.46, p. 17).

## Related topics

- [Divergence theorem for the six faces of a box](../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/charge-conservation-through-the-faces-of-a-box/sum-box-outward-flux-eq-integral-diverge.md) — the rectangular-box flux formula.
- [Green's theorem](../../real-functions/multivariable-calculus/greens-theorem.md) — the circulation formula in the plane.

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, June 18, 2014, §2.5, Theorem 2.23, equation (2.10), p. 32; §1.12, Theorem 1.46, p. 17.
