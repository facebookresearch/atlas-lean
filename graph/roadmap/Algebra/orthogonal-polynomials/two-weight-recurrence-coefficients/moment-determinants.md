# Moment determinants for two-weight recurrence coefficients

Take two positive weights $w_1,w_2$ on the real line with moments $\nu^{(j)}_t=\int_{\mathbb R}x^t w_j(x)\,dx$ of all nonnegative orders. For $n,m\ge0$ write $N=n+m$. Form a square matrix $M_{n,m}$ with rows $i=0,\ldots,N-1$. In row $i$, put the entries $\nu^{(1)}_{i+u}$ for $u=0,\ldots,n-1$ **first**, followed by $\nu^{(2)}_{i+v}$ for $v=0,\ldots,m-1$, each block in increasing order. Set $\tau_{n,m}=\det M_{n,m}$, including $\tau_{0,0}=1$. Assume **every** index $(n,m)$ is normal, meaning $\tau_{n,m}\ne0$.

Let $P_{n,m}$ be the monic polynomial of degree $N$ whose integrals against $x^t w_1$ vanish for $0\le t<n$ and against $x^t w_2$ for $0\le t<m$. Write its nearest-neighbor recurrences as

$$
\begin{aligned}
P_{n+1,m}&=(x-c_{n,m})P_{n,m}-a_{n,m}P_{n-1,m}-b_{n,m}P_{n,m-1},\\
P_{n,m+1}&=(x-d_{n,m})P_{n,m}-a_{n,m}P_{n-1,m}-b_{n,m}P_{n,m-1}.
\end{aligned}
$$

Here $P_{0,0}=1$; omit a term with a negative index, with $a_{0,m}=0$ and $b_{n,0}=0$. The coefficients of the two backward neighbors are given by

$$
\begin{aligned}
a_{n,m}&=\frac{\tau_{n+1,m}\tau_{n-1,m}}{\tau_{n,m}^2} &&(n>0),\\
b_{n,m}&=\frac{\tau_{n,m+1}\tau_{n,m-1}}{\tau_{n,m}^2} &&(m>0).
\end{aligned}
$$

For all $n,m\ge0$, the difference of the two remaining coefficients is

$$
d_{n,m}-c_{n,m}=\frac{\tau_{n,m}\tau_{n+1,m+1}}{\tau_{n+1,m}\tau_{n,m+1}}.
$$

## Depends on

- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) defines the moments $\nu^{(j)}_t$ and the integrals in the orthogonality conditions.
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for the monic type II polynomials with the two sets of orthogonality conditions in (1.6) (v1, p. 3).
- [Finite Hankel matrix](../../../LinearAlgebra/special-matrices/hankel-matrices/hankel-fin.md) gives the moment entry rule $\nu_{i+j}$ used in each rectangular column block of (2.10), and the [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md) defines $\tau_{n,m}$ for the full square matrix.
- Van Assche, (1.5)–(1.6) and Theorem 2.1, (2.4)–(2.5) (v1, pp. 2–3, 6), for normality, the choice of recurrence coefficients and the boundary conventions.

## Proof depends on

- Van Assche, (1.8) (v1, p. 3) and the bordered moment determinant for $P_{n,m}$ (p. 8), for the ratios of the first nonvanishing moments that give $a_{n,m}$ and $b_{n,m}$.
- The determinant representation on v1 p. 8 gives a factor $(-1)^m$ when the new column of first-weight moments is moved past the $m$ second-weight columns; this sign occurs on both sides of the moment ratio for $a_{n,m}$.
- Van Assche, (2.7) and (2.11) (v1, pp. 7–8), for the transfer-matrix entry compared with the difference of the two recurrences to identify $d_{n,m}-c_{n,m}$.

## Expansion

Formalize the three determinant ratios of Theorem 2.2 with the indicated column order and the separate axis conventions.

## Sources

- Walter Van Assche, [*Nearest neighbor recurrence relations for multiple orthogonal polynomials*](https://doi.org/10.1016/j.jat.2011.05.003), *Journal of Approximation Theory* **163** (2011), no. 10, 1427–1448. Locators for [arXiv:1104.3778v1](https://arxiv.org/abs/1104.3778v1): moment and orthogonality conditions (1.5)–(1.6), pp. 2–3; Theorem 2.1, (2.4)–(2.5), p. 6; Theorem 2.2, (2.10)–(2.11), pp. 7–8, with the alternate computation (2.12), p. 9.
