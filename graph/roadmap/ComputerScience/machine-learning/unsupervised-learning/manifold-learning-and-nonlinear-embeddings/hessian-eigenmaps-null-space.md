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

## Proof depends on

- [Tangent and isometric Hessians have the same Frobenius norm](tangent-and-isometric-hessian-norms.md)
- [Hessian functional in isometric coordinates](hessian-functional-in-isometric-coordinates.md)
- [The Hessian on Euclidean space is the second derivative](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/hessian-vector-space-eq-fderiv-fderiv.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- Constancy of a differentiable map with zero derivative on a connected open set.

## Sources

- D. L. Donoho and C. Grimes, *Hessian eigenmaps: Locally linear embedding techniques for high-dimensional data*, PNAS 100(10) (2003), 5591–5596, [§4, Theorem and Corollary](https://pmc.ncbi.nlm.nih.gov/articles/PMC156245/#sec6). See also the abstract (p. 5591) and the Appendix, proof of Lemma 1 and comparison following Lemma 2.
- Mathlib, [`IsOpen.exists_is_const_of_fderiv_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L619), for the connected open set criterion.
