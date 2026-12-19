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
- [Frobenius norm](../../../../Analysis/partial-differential-equations/elliptic-equations/hessian-estimates-for-the-equation/frobenius-norm.md)

## Proof depends on

- [The Hessian on Euclidean space is the second derivative](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/hessian-vector-space-eq-fderiv-fderiv.md)
- [Length of a path in a manifold](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/length-of-a-path-in-a-manifold.md) and [Riemannian extended distance](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-extended-distance.md) for the implication from local distance preservation to $D\psi(\theta):\mathbb R^d\to T_mM$ being a linear isometry.
- Normality of the acceleration of a geodesic and zero tangential acceleration at $t=0$ of $\delta(t)=\tau_m(tv)$ for $v\in\mathbb R^d$, with $x_m(\delta(t))=tv$ in the projection chart.
- Equality of the normal components of acceleration for two $C^2$ curves in $M$ through $m$ with the same initial velocity (Appendix, (A5)).
- [Fréchet derivative of a composition](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md) and the second-order chain rule for comparing the two Hessian matrices in the tangent basis induced by $D\psi(\theta)$; invariance of the Frobenius norm under orthogonal changes of basis.

## Sources

- D. L. Donoho and C. Grimes, *Hessian eigenmaps: Locally linear embedding techniques for high-dimensional data*, PNAS 100(10) (2003), 5591–5596, [§3 (LocISO1), §4 (projection chart), Appendix, Lemma 2 and (A1)–(A4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC156245/#sec19), [Lemmas 3 and 4 and the normal acceleration identity (A5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC156245/#sec21).
- Mathlib, [`iteratedFDeriv_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Comp.lean#L271), for the chain rule at order two.
