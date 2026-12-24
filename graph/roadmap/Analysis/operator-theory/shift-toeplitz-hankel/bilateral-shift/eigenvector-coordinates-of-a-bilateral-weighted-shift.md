# Eigenvector coordinates of a bilateral weighted shift

Let $(w_j)_{j\in\mathbb Z}$ be a bounded sequence of strictly positive real numbers.
On $\ell^2(\mathbb Z;\mathbb C)$ let $T$ be the forward weighted shift,
with $(Tx)_{j+1}=w_j x_j$. Suppose $x\in\ell^2(\mathbb Z;\mathbb C)$ is nonzero
and $Tx=\lambda x$ for some $\lambda\in\mathbb C\setminus\{0\}$.

The coordinates satisfy $\lambda x_{j+1}=w_jx_j$ for every $j\in\mathbb Z$.
For each integer $n\ge 1$, put

$$
P_n=\prod_{j=0}^{n-1}w_j,\qquad Q_n=\prod_{j=-n}^{-1}w_j.
$$

Then the coordinates on the two sides of the origin are

$$
x_n=\frac{P_n}{\lambda^n}x_0,\qquad x_{-n}=\frac{\lambda^n}{Q_n}x_0.
$$

## Depends on

- [Bilateral forward shift](bilateral-shift-clm.md)
- [Diagonal multiplication on a square-summable family](../../integral-and-multiplication/diagonal-operators/diagonal-clm.md)
- [Eigenvector of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)

## Proof depends on

- [Coordinates of a diagonal operator](../../integral-and-multiplication/diagonal-operators/diagonal-clm-apply.md)
- [Pointwise scalar multiplication on square-summable families](../../integral-and-multiplication/diagonal-operators/lp-smul-apply.md)

## Sources

- Emma D’Aniello and Martina Maiuriello, [*On the spectrum of weighted shifts*](https://arxiv.org/pdf/2210.01510v1), arXiv:2210.01510v1 (2022), proof of Proposition 3.2.1(1), Case 1.A, p. 15, the two displays immediately before (♠). The proposition assumes tail limits; the coordinate calculation uses only the recurrence and nonvanishing of the divisors. [University of Campania publication record](https://iris.unicampania.it/handle/11591/483529): *RACSAM* **117** (2023).
