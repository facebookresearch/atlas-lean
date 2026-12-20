# Decay of Dirichlet heat flow at the first eigenvalue

Let $\Omega\subset\mathbb R^n$ be a nonempty bounded open set with smooth boundary. Take a real orthonormal basis $(w_j)_{j\ge1}$ of $L^2(\Omega)$ consisting of Dirichlet eigenfunctions of $-\Delta$: each $w_j$ vanishes on $\partial\Omega$ and satisfies $-\Delta w_j=\lambda_j w_j$ in $\Omega$. Write $\lambda_1>0$ for the least eigenvalue.

Let $g\in L^2(\Omega)$ be real initial data for the heat equation $u_t=\Delta u$ with zero Dirichlet boundary values. Suppose the evolution at positive time is represented in $L^2(\Omega)$ by

$$
u(\cdot,t)=\sum_{j=1}^{\infty} e^{-\lambda_j t}\langle g,w_j\rangle_{L^2(\Omega)}w_j.
$$

Then, for every $t>0$,

$$
\|u(\cdot,t)\|_{L^2(\Omega)}\le e^{-\lambda_1t}\|g\|_{L^2(\Omega)}.
$$

In particular, the temperature tends to zero in $L^2(\Omega)$ as $t\to\infty$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Dirichlet spectrum of an open set](../../../p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md)
- [Bounded diagonal operator on a Hilbert basis](../../../../operator-theory/integral-and-multiplication/diagonal-operators/diagonal-operator.md): the expansion acts on the coefficients of the initial data in the given Hilbert basis.

## Proof depends on

- [Squared $\ell^2$ norm as a sum of squared coordinates](../../../../function-spaces/rellich-kondrachov-theorem/norm-sq-eq-tsum.md): by Parseval in the stated basis, the squared norm at time $t$ is $\sum_j e^{-2\lambda_jt}|\langle g,w_j\rangle|^2$. Since $\lambda_j\ge\lambda_1$, this is at most $e^{-2\lambda_1 t}\sum_j|\langle g,w_j\rangle|^2=e^{-2\lambda_1 t}\|g\|_2^2$.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§5.4, homogeneous boundary problem, pp. 154–155](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=157), [Dirichlet eigenbasis and (5.12), pp. 156–157](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=159), and [Remark 5.13, pp. 157–158](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=160) (decay estimate and norm limit).

## Related topics

- [Operator norm bound for diagonal operators](../../../../operator-theory/integral-and-multiplication/diagonal-operators/norm-diagonal-clm-le.md)
