# Compatibility of two-weight recurrence coefficients on a lattice square

Consider two positive weights on $\mathbb R$ with all moments finite. Assume every multi-index $(n,m)\in\mathbb N^2$ is normal: the moment determinant with $n$ columns from the first weight followed by $m$ from the second is nonzero. Let $P_{n,m}$ be the monic type II polynomial of degree $n+m$, orthogonal to the powers $1,\ldots,x^{n-1}$ for the first weight and $1,\ldots,x^{m-1}$ for the second, with no conditions for a weight whose index is zero.

Use $c_{n,m}$ in the forward $n$-direction and $d_{n,m}$ in the forward $m$-direction. Both recurrences subtract the same backward terms: with $a,b,c,d$ evaluated at $(n,m)$ they read

$$
\begin{aligned}
P_{n+1,m}&=(x-c)P_{n,m}-aP_{n-1,m}-bP_{n,m-1},\\
P_{n,m+1}&=(x-d)P_{n,m}-aP_{n-1,m}-bP_{n,m-1}.
\end{aligned}
$$

Omit a negative-index term, with $a_{0,m}=0$ and $b_{n,0}=0$. For any array $f=f_{n,m}$, write $f_1=f_{n+1,m}$ and $f_2=f_{n,m+1}$, and use $f_{-1}=f_{n-1,m}$ and $f_{-2}=f_{n,m-1}$ only when the lower index exists. Then for all $n,m\ge0$,

$$
d_1-d=c_2-c,\qquad (a+b)_1-(a+b)_2=d_1 c-d c_2.
$$

The other two identities, each in its own range, are

$$
\frac{a_2}{a}=\frac{c-d}{(c-d)_{-1}}\quad(n>0),\qquad
\frac{b_1}{b}=\frac{c-d}{(c-d)_{-2}}\quad(m>0).
$$

## Depends on

- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) defines the moments of the two weights and the integrals in the orthogonality conditions.
- [Moment determinants for two-weight recurrence coefficients](moment-determinants.md) specifies the normality assumption and coefficient conventions and identifies the nonzero denominators in the two ratio identities.
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) and Van Assche, (1.6) and (2.4)–(2.5) (v1, pp. 3, 6), for type II orthogonality and the two recurrences at each index.

## Proof depends on

- Van Assche, (2.7)–(2.9) and (3.5) (v1, pp. 7, 10): transporting the invertible matrix $Y_{n,m}$ to $(n+1,m+1)$ in the two orders gives the same product of transfer matrices after cancellation.
- The coefficient of $z$ and the constant term of the $(1,1)$ entry of the difference in (3.5) give (3.1) and (3.2) (v1, p. 10).
- [Moment determinants for two-weight recurrence coefficients](moment-determinants.md) and the two forms (2.11)–(2.12) of the coefficient difference give (3.3) and (3.4) from the other entries of the first row (v1, pp. 8–10).

## Expansion

Formalize the four necessary difference equations of Theorem 3.1, keeping each backward shift inside its domain.

## Sources

- Walter Van Assche, [*Nearest neighbor recurrence relations for multiple orthogonal polynomials*](https://doi.org/10.1016/j.jat.2011.05.003), *Journal of Approximation Theory* **163** (2011), no. 10, 1427–1448. Locators for [arXiv:1104.3778v1](https://arxiv.org/abs/1104.3778v1): (1.5)–(1.6), pp. 2–3; (2.4)–(2.5), p. 6; Theorem 3.1, (3.1)–(3.4), p. 9, and the square relation (3.5) and proof, p. 10.
