# Connection coefficients for a dilated Bessel polynomial

**Theorem (Berg–Vignat, (7) and Theorem 2.1, pp. 2–4).** For each integer $s\ge 0$, let

$$
q_s(u)=\sum_{r=0}^{s}\frac{2^r s!\,(2s-r)!}{(2s)!\,(s-r)!\,r!}\,u^r.
$$

If $n\ge 0$ is an integer and $a\in[0,1]$, then for every real $u$,

$$
q_n(au)=\sum_{j=0}^{n}c_j^{(n)}(a)q_j(u).
$$

The top coefficient is $c_n^{(n)}(a)=a^n$. For $0\le j<n$, the coefficients are

$$
c_j^{(n)}(a)=a^j\frac{\binom{n}{j}}{\binom{2n}{2j}}
\sum_{r=1}^{\min(n-j,j+1)}\binom{n+1}{j+1-r}\binom{n-j-1}{r-1}(1-a)^r.
$$

The formula gives nonnegative coefficients, and setting $u=0$ in the expansion gives their sum as $1$, since $q_s(0)=1$ for every $s$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over the real numbers, for the dilation and expansion.

## Sources

- Christian Berg and Christophe Vignat, [*Linearization coefficients of Bessel polynomials and properties of Student $t$-distributions*](https://doi.org/10.1007/s00365-006-0643-6), *Constructive Approximation* **27** (2008), no. 1, 15–32. Locators in [arXiv:math/0506458v1](https://arxiv.org/pdf/math/0506458v1): (1)–(2), p. 1, for the normalization; (7) and the remarks after (9), p. 2, for the expansion and unit sum; Theorem 2.1, pp. 3–4, for the coefficient formula.
