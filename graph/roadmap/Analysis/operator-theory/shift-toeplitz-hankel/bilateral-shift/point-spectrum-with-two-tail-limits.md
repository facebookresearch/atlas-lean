# Point spectrum of a bilateral weighted shift with two tail limits

Let $(w_j)_{j\in\mathbb Z}$ be a bounded sequence of strictly positive real numbers.
Suppose the limits

$$
L=\lim_{n\to\infty}w_{-n},\qquad R=\lim_{n\to\infty}w_n
$$

exist. Either limit may be zero. On $\ell^2(\mathbb Z;\mathbb C)$ let $T$
be the forward weighted shift given by $(Tx)_{j+1}=w_jx_j$. Its point spectrum
$\sigma_p(T)$ consists of the scalars $\lambda\in\mathbb C$ for which
$Tx=\lambda x$ has a nonzero solution in this space.

If $L<R$, then $\sigma_p(T)=\varnothing$. If $R\le L$, then

$$
\{\lambda\in\mathbb C:R<|\lambda|<L\}
\subseteq \sigma_p(T) \subseteq
\{\lambda\in\mathbb C:R\le |\lambda|\le L\}.
$$

For $R\le L$, these inclusions leave membership at positive boundary radii
undecided. When $R=L$, the open annulus is empty. Zero is never an eigenvalue.

## Depends on

- [Bilateral forward shift](bilateral-shift-clm.md)
- [Diagonal multiplication on a square-summable family](../../integral-and-multiplication/diagonal-operators/diagonal-clm.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [Eigenvector coordinates of a bilateral weighted shift](eigenvector-coordinates-of-a-bilateral-weighted-shift.md)
- [Convergence of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md)

## Sources

- Emma D’Aniello and Martina Maiuriello, [*On the spectrum of weighted shifts*](https://arxiv.org/pdf/2210.01510v1), arXiv:2210.01510v1 (2022), the injectivity observation following Definition 2.2.1, p. 5, and Proposition 3.2.1(1)–(2), pp. 14–18, with $p=2$, $w_-=L$ and $w_+=R$. [University of Campania publication record](https://iris.unicampania.it/handle/11591/483529): *RACSAM* **117** (2023).
