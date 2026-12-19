# Tangent and isometric Hessians have the same Frobenius norm

Let $\psi:\Theta\to\mathbb R^n$ be a smooth locally isometric embedding of a nonempty connected open set $\Theta\subseteq\mathbb R^d$, with $d<n$, and give $M=\psi(\Theta)$ the induced Riemannian metric. Let $f\in C^\infty(M,\mathbb R)$.

At every point $m=\psi(\theta)$ of $M$, the tangent Hessian in any orthonormal tangent basis and the ordinary Hessian of the pullback in the parameter coordinates satisfy

$$
\|H_f^{\mathrm{tan}}(m)\|_F
=\|\operatorname{Hess}(f\circ\psi)(\theta)\|_F.
$$

## Depends on

- [Locally isometric parametrizations for Hessian eigenmaps](hessian-eigenmaps-parametrization.md)
- [Hessian in tangent coordinates](tangent-hessian.md)
- [Map of class C^n between charted spaces](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-maps-between-manifolds/smooth-map-between-manifolds/map-of-class-cn.md)
- [Hessian matrix](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Frobenius norm](../../../../Analysis/partial-differential-equations/hessian-estimates-for-the-equation/frobenius-norm.md)

## Proof depends on

- [The Hessian on Euclidean space is the second derivative](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/hessian-vector-space-eq-fderiv-fderiv.md)
- Normality of the ambient accelerations at $m$ of a geodesic and of $t\mapsto\tau_m(tv)$, where $v$ is its initial velocity in tangent coordinates (Appendix, Lemmas 3 and 4).

## Sources

- D. L. Donoho and C. Grimes, *Hessian eigenmaps: Locally linear embedding techniques for high-dimensional data*, PNAS 100(10) (2003), 5591–5596, [Appendix, definition of the Hessian in isometric coordinates and Lemma 2, including (A1)–(A4) and Lemmas 3 and 4](https://pmc.ncbi.nlm.nih.gov/articles/PMC156245/#sec19).
