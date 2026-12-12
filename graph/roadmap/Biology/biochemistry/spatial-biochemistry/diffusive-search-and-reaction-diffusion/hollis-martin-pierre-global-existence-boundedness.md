# Hollis-Martin-Pierre theorem: global existence and boundedness for two-component reaction-diffusion systems with mass control and triangular structure

Two-component reaction-diffusion systems that preserve nonnegativity have global solutions, whatever the diffusion coefficients, when one reaction term grows at most linearly and the total mass is controlled.

Consider $u_t=d_1\Delta u+f(u,v)$, $v_t=d_2\Delta v+g(u,v)$ on a bounded smooth domain with homogeneous Neumann or Dirichlet conditions, $d_1,d_2>0$, $f,g$ locally Lipschitz and quasi-positive, and bounded nonnegative initial data. Assume $f(u,v)\le C(1+u+v)$, $f+g\le C(1+u+v)$ for $u,v\ge0$, and that $g$ grows at most polynomially.

**Theorem (Hollis, Martin and Pierre, 1987).** Under the hypotheses above, the solution exists globally in time; if in addition $f+g\le0$ and the source's conditions for uniform bounds hold, it is uniformly bounded:

$$
T_{\max}=\infty,\qquad f+g\le0\ \implies\ \sup_{t\ge0}\bigl(\|u(t)\|_{L^{\infty}}+\|v(t)\|_{L^{\infty}}\bigr)<\infty .
$$

Unlike earlier results, no relation between $d_1$ and $d_2$ is assumed; the triangular structure, with $f$ controlled by an affine function, is what replaces equal diffusion.

## Depends on

None.

## Proof depends on

- [Weak maximum principle for second-order uniformly parabolic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/weak-maximum-principle-for-parabolic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-component reaction-diffusion systems with mass control.
2. $L^1$ and $L^p$ a priori bounds via duality.
3. Use of the triangular (affinely bounded) structure to bootstrap to $L^\infty$.
4. Global existence and uniform boundedness.

## Sources

- [S. L. Hollis, R. H. Martin and M. Pierre, *Global existence and boundedness in reaction-diffusion systems*, SIAM Journal on Mathematical Analysis 18(3) (1987), 744-761.](https://doi.org/10.1137/0518057)
