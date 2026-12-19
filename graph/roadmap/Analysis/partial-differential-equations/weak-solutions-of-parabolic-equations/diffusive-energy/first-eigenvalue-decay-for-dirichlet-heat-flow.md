# Decay of Dirichlet heat flow at the first eigenvalue

Let $\Omega\subset\mathbb R^n$ be a nonempty bounded open set with smooth boundary. Let $0<\lambda_1\le\lambda_2\le\cdots$ be the Dirichlet eigenvalues of $-\Delta$ on $\Omega$, counted with multiplicity, and take a real orthonormal basis $(w_j)_{j\ge1}$ of $L^2(\Omega)$ of smooth functions on $\mathbb R^n$ such that each $w_j$ vanishes on $\partial\Omega$ and satisfies $-\Delta w_j=\lambda_j w_j$ in $\Omega$.

Let $g\in L^2(\Omega)$ be real initial data for the heat equation $u_t=\Delta u$ with zero Dirichlet boundary values. Suppose the evolution at positive time is represented in $L^2(\Omega)$ by

$$
u(\cdot,t)=\sum_{j=1}^{\infty} e^{-\lambda_j t}\langle g,w_j\rangle_{L^2(\Omega)}w_j.
$$

Then, for every $t>0$,

$$
\|u(\cdot,t)\|_{L^2(\Omega)}\le e^{-\lambda_1t}\|g\|_{L^2(\Omega)}.
$$

In particular, the temperature tends to zero in $L^2(\Omega)$ as $t\to\infty$.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§5.4, homogeneous boundary problem, pp. 154–155](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=157), [Dirichlet eigenbasis and (5.12), pp. 156–157](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=159), and [Remark 5.13, pp. 157–158](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=160) (decay estimate and norm limit).
