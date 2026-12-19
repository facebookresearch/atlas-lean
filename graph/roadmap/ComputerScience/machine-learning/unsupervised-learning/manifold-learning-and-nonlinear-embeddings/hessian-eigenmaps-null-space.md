# Null space of the Hessian functional

Let $\psi:\Theta\to\mathbb R^n$ be a smooth locally isometric embedding of a nonempty connected open set $\Theta\subseteq\mathbb R^d$, with $d<n$. Give $M=\psi(\Theta)$ its induced metric and let $\mu$ be a probability measure on $M$ whose density relative to Riemannian volume is strictly positive at every point of $M$.

Write $\phi_i(m)=(\psi^{-1}(m))_i$ for $1\le i\le d$, and let $1$ denote the constant function of value one on $M$. Then

$$
\{f\in C^2(M,\mathbb R):\mathcal H(f)=0\}
=\operatorname{span}_{\mathbb R}\{1,\phi_1,\ldots,\phi_d\}.
$$

This null space has dimension $d+1$. Consequently, if $1,w_1,\ldots,w_d$ is a basis of this null space, there are an invertible matrix $A\in\mathbb R^{d\times d}$ and a vector $b\in\mathbb R^d$ such that $(w_1(m),\ldots,w_d(m))=A\,\psi^{-1}(m)+b$ for every $m\in M$.

## Depends on

- [Locally isometric parametrizations for Hessian eigenmaps](hessian-eigenmaps-parametrization.md)
- [Smooth embeddings](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Hessian functional for Hessian eigenmaps](hessian-eigenmaps-functional.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Riemannian volume](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Map of class C^n between charted spaces](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-maps-between-manifolds/smooth-map-between-manifolds/map-of-class-cn.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)

## Proof depends on

- [Tangent and isometric Hessians have the same Frobenius norm](tangent-and-isometric-hessian-norms.md)
- [Fréchet derivative of a composition](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md) and the second-order chain rule for pointwise transfer from $C^\infty$ to $C^2$: at each $\theta$, the quadratic Taylor polynomial of $f\circ\psi$ composed with $\psi^{-1}$ matches the value and first two derivatives of $f$ in both charts at $\psi(\theta)$.
- [Hessian functional in isometric coordinates](hessian-functional-in-isometric-coordinates.md) for smooth functions, and the [Change of variables formula for expected values](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md) for the continuous nonnegative squared Hessian norm of the $C^2$ pullback.
- [The Hessian on Euclidean space is the second derivative](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/hessian-vector-space-eq-fderiv-fderiv.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md) for the continuous squared Hessian norm on $\Theta$ and zero. The pushforward by $\psi^{-1}$ has full support: each nonempty open set has positive mass, so a set of full measure is dense.
- [Is Locally Constant of mfderiv eq zero](../../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/is-locally-constant-of-mfderiv-eq-zero.md) on the connected open domain $\Theta$. The zero-derivative criterion for global constancy applies first to $D(f\circ\psi)$ and then to $f\circ\psi$ minus its linear part.

## Sources

- D. L. Donoho and C. Grimes, *Hessian eigenmaps: Locally linear embedding techniques for high-dimensional data*, PNAS 100(10) (2003), 5591–5596, [§4, Theorem and Corollary](https://pmc.ncbi.nlm.nih.gov/articles/PMC156245/#sec6). See also the abstract (p. 5591) and the Appendix, proof of Lemma 1 and comparison following Lemma 2.
- Mathlib, [`iteratedFDeriv_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Comp.lean#L271), for composition through order two.
- Mathlib, [`MeasureTheory.withDensity_apply_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/WithDensity.lean#L302), for null sets under a positive density, and [`MeasureTheory.Measure.dense_of_ae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L108) and [`MeasureTheory.Measure.eq_of_ae_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L128), for full support and continuity.
- Mathlib, [`IsOpen.exists_is_const_of_fderiv_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L619), for the connected open set criterion.
