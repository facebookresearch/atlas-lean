# Levi form on the complex tangent of an oriented boundary

Let $U\subseteq\mathbb C^n$ be open with smooth boundary and let $r$ be a smooth real local defining function at $p\in\partial U$: $dr(p)\ne0$, the boundary is $r=0$, and the side $U$ is $r<0$. The type $(1,0)$ tangent vectors have coefficients $v\in\mathbb C^n$ satisfying $\sum_j r_{z_j}(p)v_j=0$. The Levi form for $r$ at $p$ is the Hermitian form on **this tangent space** with quadratic values

$$L_{r,p}(v)=\sum_{j,k}\overline{v_j}\,r_{\bar z_j z_k}(p)\,v_k.$$

The boundary is Levi pseudoconvex at $p$ if these values are nonnegative, and strongly pseudoconvex there if they are positive for every nonzero tangential $v$. The inertia records the numbers of positive, negative and zero eigenvalues of the self-adjoint operator representing the restricted form in the induced standard Hermitian inner product, counted with multiplicity.

## Depends on

- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Has Smooth Boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Complex Hessian](../complex-hessian.md): that page puts the unbarred derivative in the row, with entries $r_{z_j\bar z_k}$. Here $H_r$ is its transpose, with entries $r_{\bar z_j z_k}$, so the tangential quadratic value is $v^*H_rv$.
- [Eigenvalues of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Bar Deriv Along](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): take the coordinate direction $e_j$ for the barred derivative; for real $r$, the unbarred first derivative is its complex conjugate.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.3, pp. 63–64 (type $(1,0)$ tangency), Definition 2.3.5, p. 66, and the discussion of inertia before Proposition 2.3.6, p. 68.
