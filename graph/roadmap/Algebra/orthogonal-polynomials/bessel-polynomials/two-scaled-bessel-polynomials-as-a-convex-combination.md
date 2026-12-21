# Two scaled Bessel polynomials as a convex combination

**Theorem (Berg–Vignat, (9), p. 2, and Theorem 2.4, p. 4).** For each integer $s\ge 0$, define

$$
q_s(u)=\sum_{r=0}^{s}\frac{2^r s!\,(2s-r)!}{(2s)!\,(s-r)!\,r!}\,u^r.
$$

Let $n,m$ be nonnegative integers and $a\in[0,1]$. There are nonnegative real coefficients $\beta_j$ for $\min(n,m)\le j\le n+m$, with sum $1$, such that for every real $u$,

$$
q_n(au)q_m((1-a)u)=\sum_{j=\min(n,m)}^{n+m}\beta_j q_j(u).
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over the real numbers, for the scaled product and the expansion.

## Proof depends on

- [Connection coefficients for a dilated Bessel polynomial](dilated-bessel-polynomial-connection-coefficients.md) gives nonnegativity when $m=0$ because $q_0=1$. Swapping $n,m$ and $a,1-a$ gives the case $n=0$ (Berg–Vignat, §3.4, (25), p. 12, and the proof of Theorem 2.4, p. 13).
- [Recurrence for scaled Bessel product coefficients](scaled-bessel-product-coefficient-recurrence.md) starts the induction on the coefficient index with $\beta_0^{(n,m)}(a)=0$ when both degrees are positive. The recurrence preserves nonnegativity. If $j+1<\min(n,m)$, then $j$ is below the minimum degree in both terms on the right of the recurrence, so both terms vanish by induction. Evaluating the resulting expansion at $u=0$ gives unit sum (Berg–Vignat, §3.4, p. 13, and the remarks after (9), p. 2).

## Sources

- Christian Berg and Christophe Vignat, [*Linearization coefficients of Bessel polynomials and properties of Student $t$-distributions*](https://doi.org/10.1007/s00365-006-0643-6), *Constructive Approximation* **27** (2008), no. 1, 15–32. Locators in [arXiv:math/0506458v1](https://arxiv.org/pdf/math/0506458v1): (1)–(2), p. 1, for the normalization; (9) and the remarks following it, p. 2, for the index interval and unit sum; Theorem 2.4, p. 4, for nonnegativity; §3.4, pp. 12–13, for its proof.
