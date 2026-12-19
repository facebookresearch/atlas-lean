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
- [Normal derivative along a defining function](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/normal-deriv.md) — the outward unit vector is the normalized gradient of a defining function negative inside the region.
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Surface measure on the boundary](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Gradient of a function on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)

## Proof depends on

- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md) — the Gauss divergence theorem in item 1, for dimensions at least two.
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)

## Expansion

Attach the dimension-one case of the divergence theorem on bounded open sets with $C^1$ boundary used in Hunter, Theorem 1.46 (p. 17), in the proof of (2.10) (p. 32).

## Related topics

- [Divergence theorem for the six faces of a box](../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/charge-conservation-through-the-faces-of-a-box/sum-box-outward-flux-eq-integral-diverge.md) — the rectangular-box flux formula.
- [Green's theorem](../../real-functions/multivariable-calculus/integration-in-several-variables/greens-theorem.md) — the circulation formula in the plane.

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, June 18, 2014, §1.10.3, p. 16 (outward unit normal in boundary graph coordinates); §2.5, Theorem 2.23, equation (2.10), p. 32; §1.12, Theorem 1.46, p. 17.
