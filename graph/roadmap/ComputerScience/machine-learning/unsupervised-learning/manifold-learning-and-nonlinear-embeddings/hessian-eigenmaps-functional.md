# Hessian functional for Hessian eigenmaps

Let $M\subset\mathbb R^n$ be a smooth $d$-dimensional embedded submanifold without boundary, with the induced metric. Let $\mu$ be a probability measure on $M$ whose density relative to Riemannian volume is strictly positive at every point of $M$.

For $f\in C^2(M,\mathbb R)$, take the tangent Hessian in orthonormal tangent coordinates at each point. The **Hessian functional** is the nonnegative integral

$$
\mathcal H(f)=\int_M\|H_f^{\mathrm{tan}}(m)\|_F^2\,d\mu(m),
\qquad \|A\|_F^2=\sum_{i,j=1}^d A_{ij}^2
$$

for a real $d\times d$ matrix $A$. The integrand does not depend on the orthonormal basis chosen at each point, and $\mathcal H(f)$ takes values in $[0,\infty]$. The null space consists of those $f$ for which this integral is zero.

## Depends on

- [Hessian in tangent coordinates](tangent-hessian.md)
- [Manifold of smoothness class n](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Map of class C^n between charted spaces](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-maps-between-manifolds/smooth-map-between-manifolds/map-of-class-cn.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Riemannian volume](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Frobenius norm](../../../../Analysis/partial-differential-equations/elliptic-equations/hessian-estimates-for-the-equation/frobenius-norm.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

None.

## Sources

- D. L. Donoho and C. Grimes, *Hessian eigenmaps: Locally linear embedding techniques for high-dimensional data*, PNAS 100(10) (2003), 5591–5596, [§4, second display and the condition on the measure immediately below it; Appendix, proof of Lemma 2 for the choice of basis](https://pmc.ncbi.nlm.nih.gov/articles/PMC156245/#sec5).
