# Higher-dimensional H¹ and L² a priori error estimates for conforming Lagrange FEM

Combining Céa's lemma, Aubin–Nitsche duality, and Lagrange interpolation estimates yields optimal $O(h^r)$ energy-norm error bounds for degree-$r$ conforming finite elements whenever $H^{r+1}$ embeds in the continuous functions, and, in dimension at most three and under $H^2$-regularity of the adjoint problem, $O(h^{r+1})$ $L^2$-norm error bounds.

Let $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) be a bounded polyhedral domain with a shape-regular conforming simplicial triangulation $\mathcal{T}_h$ of mesh size $h$, and let $V_{h,0} \subset H^1_0(\Omega)$ be the degree-$r$ ($r \ge 1$) Lagrange finite-element space. Let $a(\cdot, \cdot)$ be a bounded (constant $M$) and coercive (constant $\alpha > 0$) bilinear form on $H^1_0(\Omega)$, let $u \in H^1_0(\Omega)$ solve $a(u, v) = (f, v)_{L^2}$ for all $v \in H^1_0(\Omega)$, and let $u_h \in V_{h,0}$ be its Galerkin approximation.

1. (**$H^1$ energy error bound**) If $u \in H^{s}(\Omega)$ with an integer $s$ satisfying $d / 2 < s \le r + 1$ (for $d \le 3$ and $r \ge 1$, $s = r + 1$ satisfies $s > d / 2$), then by Céa's lemma and nodal interpolation,

$$
\|u - u_h\|_{H^1(\Omega)} \le \frac{M}{\alpha} \|u - I_h u\|_{H^1(\Omega)} \le C(d, r, \sigma, \Omega, M / \alpha) \, h^{s - 1} |u|_{H^s(\Omega)}.
$$

2. (**$L^2$ error bound by Aubin–Nitsche duality**) Suppose in addition that the adjoint problem is $H^2$-regular: for every $g \in L^2(\Omega)$, the solution $\varphi_g \in H^1_0(\Omega)$ of $a(v, \varphi_g) = (g, v)_{L^2}$ lies in $H^2(\Omega)$ with $\|\varphi_g\|_{H^2(\Omega)} \le C_{\mathrm{reg}} \|g\|_{L^2(\Omega)}$ (which holds, for instance, on convex polygonal or polyhedral domains with smooth coefficients). Then for $d \le 3$ and $2 \le s \le r + 1$,

$$
\|u - u_h\|_{L^2(\Omega)} \le C(d, r, \sigma, \Omega, M, \alpha, C_{\mathrm{reg}}) \, h^s |u|_{H^s(\Omega)}.
$$

For $r = 1$ and $u \in H^2(\Omega)$, this yields $O(h)$ convergence in $H^1$ and $O(h^2)$ convergence in $L^2$.

## Depends on

- [Local and global Lagrange nodal interpolation error estimates](lagrange-nodal-interpolation-error-estimate.md)
- [Céa's lemma, infimum form](../../c-a-s-lemma/norm-sub-galerkin-solution-le-i-inf.md)
- [Aubin–Nitsche lemma, infimum form](../../aubin-nitsche-lemma/aubin-nitsche-core.md)
- [Solution of a coercive variational problem](../../c-a-s-lemma/variational-solution.md)
- [Weak solution of a divergence-form elliptic equation](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-solution-on.md)

## Proof depends on

- [Local and global Lagrange nodal interpolation error estimates](lagrange-nodal-interpolation-error-estimate.md)
- [Céa's lemma, infimum form](../../c-a-s-lemma/norm-sub-galerkin-solution-le-i-inf.md)
- [Aubin–Nitsche lemma, infimum form](../../aubin-nitsche-lemma/aubin-nitsche-core.md)

## Sources

- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 5, Theorems 5.4.4 and 5.4.8, pp. 136–138.
- [P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM Classics, 2002](https://doi.org/10.1137/1.9780898719208), Chapter 3, Theorems 3.2.2 and 3.2.5, pp. 132–137.
