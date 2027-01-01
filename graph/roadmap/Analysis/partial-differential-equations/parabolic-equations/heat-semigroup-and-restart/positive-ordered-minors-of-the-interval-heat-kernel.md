# The Dirichlet heat semigroup on an ordered interval chamber has a strictly positive determinant kernel

Fix $L,\kappa>0$, an integer $m\ge1$, and the chamber $C=\{0<x_1<\cdots<x_m<L\}$. Let $e_j(x)=\sqrt{2/L}\sin(j\pi x/L)$ and

$$
 K_t(x,y)=\sum_{j\ge1}e^{-\kappa t(j\pi/L)^2}e_j(x)e_j(y),\qquad D_t(x,y)=\det[K_t(x_i,y_j)]_{i,j=1}^m.
$$

For $t>0$, $D_t$ is the Dirichlet heat kernel on $C$ for the equation $u_t=\kappa\Delta u$, with ordinary $m$-dimensional Lebesgue measure. It vanishes when either argument reaches the chamber boundary. For all interior $x,y$ and $t,s>0$,

$$
 D_{t+s}(x,y)=\int_C D_t(x,z)D_s(z,y)\,dz,\qquad D_t(x,y)>0.
$$

Thus every ordered minor of the one-dimensional interval kernel is strictly positive, with no requirement that its two ordered lists of points coincide.

## Depends on

- [Heat Solution semigroup of exp growth](heat-solution-semigroup-of-exp-growth.md)

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Weak maximum principle for the heat equation](../heat-equation/exists-mem-parabolic-boundary-is-max-on.md)

## Expansion

A good expansion links:

- The antisymmetrised sine products $\varphi_J(x)=\det[e_{j_l}(x_i)]$, $j_1<\dots<j_m$, form an orthonormal basis of $L^2(C)$ of Dirichlet eigenfunctions of $-\Delta$ with eigenvalues $\sum_l(j_l\pi/L)^2$ (no page yet).
- The expansion $D_t(x,y)=\sum_Je^{-\kappa t\lambda_J}\varphi_J(x)\varphi_J(y)$ (no page yet).
- Definition of $H^1_0$ of a bounded open set, of the Dirichlet Laplacian as the operator of the form $\int\nabla u\cdot\nabla w$, and of its heat semigroup and heat kernel (no pages yet).
- Kato's representation theorem for closed nonnegative symmetric forms (no page yet).
- The chain rule for truncations $(u-\varepsilon)^+$ in $H^1$ (no page yet).
- The Cauchy–Binet formula (no page yet).
- Hadamard's inequality bounding a determinant by the product of its column norms (no page yet).
- The Vandermonde determinant and the identity $\sin(l\theta)=\sin\theta\,U_{l-1}(\cos\theta)$ for Chebyshev polynomials of the second kind (no pages yet).
- Products of Hilbert bases of $L^2(0,L)$ form a Hilbert basis of $L^2((0,L)^m)$ (no page yet).
- The identity theorem for holomorphic functions (no page yet).
- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Weak maximum principle for the heat equation](../heat-equation/exists-mem-parabolic-boundary-is-max-on.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Locally uniform limits of holomorphic functions are holomorphic](../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=220), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.6)–(6.1.9), printed p. 210, for the one-particle Dirichlet sine modes and coefficients. The main result is derived here.
