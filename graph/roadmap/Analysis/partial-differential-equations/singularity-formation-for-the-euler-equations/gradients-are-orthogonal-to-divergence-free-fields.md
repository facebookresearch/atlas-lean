# Gradients with square integrable derivatives are orthogonal to divergence-free fields in $L^2(\mathbb R^3)$

Let $q:\mathbb R^3\to\mathbb R$ be smooth, and suppose that $\nabla q$ and all its partial derivatives of order at most two are in $L^2(\mathbb R^3)$. Let $u\in L^2(\mathbb R^3;\mathbb R^3)$ have weak divergence $0$ on $\mathbb R^3$, that is, $\int_{\mathbb R^3}u\cdot\nabla\psi\,dx=0$ for every $\psi\in C_c^\infty(\mathbb R^3)$.

**Lemma.** $\displaystyle\int_{\mathbb R^3}\nabla q\cdot u\,dx=0.$

Thus such gradients lie in the orthogonal complement of the closed subspace of the fields with weak divergence $0$.

## Depends on

- [Weak divergence on a set](../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-divergence-on.md)

## Proof depends on

- [Fourier realization of the negative Laplacian](../../operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md), for the components $G_k=\partial_kq$, which have weak derivatives through order two in $L^2$: $(1+|\xi|^2)\widehat{G_k}\in L^2$, so they lie in $H^2(\mathbb R^3)$.
- [Weighted $L^2$ realization of $H^s(\mathbb R^n)$](../../function-spaces/fourier-sobolev-spaces/weighted-fourier-realization.md), with the unitary transform of kernel $(2\pi)^{-3/2}e^{-ix\cdot\xi}$ used throughout: at $s=0$ it preserves $L^2$ inner products, and at $s=1$ it is onto, so a function whose transform $\widehat f$ satisfies $(1+|\xi|^2)^{1/2}\widehat f\in L^2$ lies in $H^1$.
- [Fourier formula for weak derivatives in $H^s(\mathbb R^n)$](../../function-spaces/fourier-sobolev-spaces/fourier-formula-for-weak-sobolev-derivatives.md), for $\widehat{\partial_jG_k}=i\xi_j\widehat{G_k}$ and for the weak gradient of an $H^1$ function.
- [Schwartz functions are dense in $H^s(\mathbb R^n)$ for $s\ge 0$](../../function-spaces/fourier-sobolev-spaces/schwartz-density-in-fourier-sobolev-spaces.md), with $s=1$, and [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for compactly supported smooth approximations in $H^1(\mathbb R^3)$: for a Schwartz $\varphi$ and a smooth cutoff $\chi_R=\chi(\cdot/R)$ equal to $1$ on the ball of radius $R$, $\nabla(\chi_R\varphi)-\nabla\varphi=(\chi_R-1)\nabla\varphi+R^{-1}(\nabla\chi)(\cdot/R)\,\varphi$, both terms tending to $0$ in $L^2$, and for $\mathbf 1_{|\xi|\le\varepsilon}\widehat G\to0$ in $L^2$, the pointwise limit $\mathbf 1_{\{0\}}\widehat G$ vanishing almost everywhere as $\{0\}$ is Lebesgue-null.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), for $|\langle f-f_n,u\rangle|\le\|f-f_n\|\,\|u\|$ when passing to limits.
- [Weak divergence on a set](../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-divergence-on.md), applied to the real and imaginary parts of each complex test function.
- Mixed partial derivatives of a smooth function are symmetric, so $\partial_jG_k=\partial_kG_j$ (plain text; Mathlib, `second_derivative_symmetric`).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
