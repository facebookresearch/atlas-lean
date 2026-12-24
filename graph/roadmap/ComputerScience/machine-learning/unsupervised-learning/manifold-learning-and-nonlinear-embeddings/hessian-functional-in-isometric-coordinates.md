# Hessian functional in isometric coordinates

Let $\psi:\Theta\to M\subset\mathbb R^n$ be a smooth locally isometric embedding onto $M$, with $\Theta\subseteq\mathbb R^d$ nonempty, open and connected and $d<n$. Give $M$ the induced Riemannian metric. Let $\mu$ be a probability measure on $M$ whose density relative to Riemannian volume is strictly positive at every point of $M$.

Write $\nu$ for the pushforward of $\mu$ by $\psi^{-1}$, so $\nu(B)=\mu(\psi(B))$ for every Borel set $B\subseteq\Theta$.

For every $f\in C^\infty(M,\mathbb R)$,

$$
\mathcal H(f)=\int_\Theta \|\operatorname{Hess}(f\circ\psi)(\theta)\|_F^2\,d\nu(\theta).
$$

## Depends on

- [Locally isometric parametrizations for Hessian eigenmaps](hessian-eigenmaps-parametrization.md)
- [Smooth embeddings](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Hessian functional for Hessian eigenmaps](hessian-eigenmaps-functional.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Riemannian volume](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Map of class C^n between charted spaces](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-maps-between-manifolds/smooth-map-between-manifolds/map-of-class-cn.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Hessian matrix](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Frobenius norm](../../../../Analysis/partial-differential-equations/elliptic-equations/hessian-estimates-for-the-equation/frobenius-norm.md)

## Proof depends on

- [Tangent and isometric Hessians have the same Frobenius norm](tangent-and-isometric-hessian-norms.md)
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md) for $\psi^{-1}:M\to\Theta$ and the continuous nonnegative function $h(\theta)=\|\operatorname{Hess}(f\circ\psi)(\theta)\|_F^2$.
- [Change of variables formula for expected values](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md) in the nonnegative case: $\int_\Theta h\,d\nu=\int_M h\circ\psi^{-1}\,d\mu$, allowing infinite integrals.

## Sources

- D. L. Donoho and C. Grimes, *Hessian eigenmaps: Locally linear embedding techniques for high-dimensional data*, PNAS 100(10) (2003), 5591–5596, [Appendix, pullback identity before Lemma 1 and equality of the two functionals after Lemma 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC156245/#sec19).
- Mathlib, [`MeasureTheory.lintegral_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Map.lean#L30), for integration against a pushforward measure.
