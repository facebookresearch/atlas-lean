# Green's second identity

Let $U\subset\mathbb R^n$ be a bounded open set with $C^1$ boundary, and let $u,v\in C^2(\overline U)$ be real-valued. With outward normal derivative $\partial_\nu$ and surface measure $dS$,

$$
\int_U(u\,\Delta v-v\,\Delta u)\,dx
=\int_{\partial U}(u\,\partial_\nu v-v\,\partial_\nu u)\,dS.
$$

There is also an interior-regularity version: if $\overline U$ is a compact region with $C^2$ boundary and interior $U$, the same identity holds for $u,v\in C^2(U)\cap C^1(\overline U)$ with $\Delta u,\Delta v\in L^1(U)$.

## Depends on

- [Domain with $C^k$ boundary](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Interior of a subset](../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Continuous derivatives up to the boundary](differentiability-up-to-the-boundary.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal derivative along a defining function](../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/normal-deriv.md) — the outward unit vector is the normalized gradient of a defining function negative inside the region.
- [Normal Derivative](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md) — its Gauss divergence theorem applies to the $C^1$ flux field in the first version in dimensions at least two.
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Divergence theorem in dimension one](divergence-theorem-in-dimension-one.md) — applies to the scalar flux $uv'-vu'$ in the version with $u,v\in C^2(\overline U)$.

## Expansion


The one-dimensional divergence theorem supplies the boundary flux step for the version with $u,v\in C^2(\overline U)$. The interior-regularity version still needs the divergence theorem for fields continuous on the closed region and continuously differentiable in its interior, with integrable divergence, as used in Driver, Chapter 43, equation (43.2), p. 897.

## Related topics

- [Divergence theorem for the six faces of a box](../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/charge-conservation-through-the-faces-of-a-box/sum-box-outward-flux-eq-integral-diverge.md) — flux through the faces of a box.
- [Stokes’ theorem for a smooth manifold with boundary](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md) — the differential-form version on smooth manifolds.

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), UC Davis, June 18, 2014, §1.10.3, p. 16 (outward unit normal in boundary graph coordinates); §2.5, Theorem 2.23, equation (2.11), p. 32; §1.12, Theorem 1.46, p. 17.
- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego, June 9, 2003, Chapter 43, equation (43.2), p. 897 (interior-regularity version).
