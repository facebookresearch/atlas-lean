# Spectrum of an invertible bilateral weighted shift with two tail limits

Let $(w_j)_{j\in\mathbb Z}$ be a bounded sequence of strictly positive real numbers
with limits

$$
L=\lim_{n\to\infty}w_{-n},\qquad R=\lim_{n\to\infty}w_n.
$$

On $\ell^2(\mathbb Z;\mathbb C)$ let $I$ be the identity and let $T$ be the
forward weighted shift given by $(Tx)_{j+1}=w_jx_j$. Assume $T$ has a bounded
two-sided inverse.
Then its spectrum, the set of $\lambda\in\mathbb C$ for which $T-\lambda I$
has no bounded two-sided inverse, is

$$
\sigma(T)=\{\lambda\in\mathbb C:\min(L,R)\le |\lambda|\le\max(L,R)\}.
$$

Both boundary circles belong to the spectrum. When $L=R$ the spectrum is a
single circle. This equality concerns spectral points, not just eigenvalues.

## Depends on

- [Bilateral forward shift](bilateral-shift-clm.md)
- [Diagonal multiplication on a square-summable family](../../integral-and-multiplication/diagonal-operators/diagonal-clm.md)
- [Invertibility in the algebra of bounded operators](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [Power norms of a bilateral weighted shift](power-norms-of-a-bilateral-weighted-shift.md)
- [Spectral radius formula](../../../operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md)
- [Bilateral backward shift](bilateral-backward-clm.md)
- [Adjoint of a diagonal operator](../../integral-and-multiplication/diagonal-operators/adjoint-diagonal-clm.md)
- [Point spectrum with two tail limits](point-spectrum-with-two-tail-limits.md)
- [Eigenvalues of a bounded operator lie in its spectrum](../../spectral-theory/spectrum-of-finite-rank-operators/has-eigenvalue-subset-spectrum.md)
- [Norm of a truncated wave](norm-sq-approx-eigen-vec.md)
- [Residual of a truncated wave](norm-sq-residual-approx-eigen-vec.md)
- [Approximate eigenvalues lie in the spectrum](../../spectral-theory/approximate-point-spectrum/mem-spectrum-of-is-approximate-eigenvalu.md)

## Sources

- Emma D’Aniello and Martina Maiuriello, [*On the spectrum of weighted shifts*](https://arxiv.org/pdf/2210.01510v1), arXiv:2210.01510v1 (2022), Definition 2.1.1, p. 3, and Proposition 3.2.2(a), pp. 18–19, for the forward shift with $p=2$, $w_-=L$ and $w_+=R$. [University of Campania publication record](https://iris.unicampania.it/handle/11591/483529): *RACSAM* **117** (2023).
