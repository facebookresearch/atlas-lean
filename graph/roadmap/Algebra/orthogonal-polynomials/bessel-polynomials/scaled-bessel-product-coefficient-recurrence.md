# Recurrence for scaled Bessel product coefficients

**Lemma (Berg–Vignat, §3.4, Lemma 3.4, (26), pp. 12–13).** For each integer $s\ge 0$, use the polynomial

$$
q_s(u)=\sum_{r=0}^{s}\frac{2^r s!\,(2s-r)!}{(2s)!\,(s-r)!\,r!}\,u^r.
$$

For nonnegative integers $n,m$ and real $a$, define the coefficients $\beta_j^{(n,m)}(a)$ by the identity, valid for every real $u$,

$$
q_n(au)q_m((1-a)u)=\sum_{j=0}^{n+m}\beta_j^{(n,m)}(a)q_j(u).
$$

This expansion is unique because the polynomials $q_j$ have degrees $j$. If $n,m\ge 1$, then $\beta_0^{(n,m)}(a)=0$ and for each integer $0\le j<n+m$,

$$
\frac{\beta_{j+1}^{(n,m)}(a)}{2j+1}=
\frac{a^2}{2n-1}\,\beta_j^{(n-1,m)}(a)
+\frac{(1-a)^2}{2m-1}\,\beta_j^{(n,m-1)}(a).
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over the real numbers, for the product expansion.

## Proof depends on

- [Derivative identity for normalized Bessel polynomials](normalized-bessel-polynomial-derivative.md). Differentiate the product expansion, use the derivative identity, and subtract the original expansion. Evaluating at $u=0$ gives $\beta_0^{(n,m)}(a)=0$; canceling the common factor $-u$ and comparing coefficients in the $q_j$ basis gives the recurrence (Berg–Vignat, §3.4, pp. 12–13).

## Sources

- Christian Berg and Christophe Vignat, [*Linearization coefficients of Bessel polynomials and properties of Student $t$-distributions*](https://doi.org/10.1007/s00365-006-0643-6), *Constructive Approximation* **27** (2008), no. 1, 15–32. Locators in [arXiv:math/0506458v1](https://arxiv.org/pdf/math/0506458v1): (1)–(2), p. 1, for the normalization; §3.4, (24), p. 12, for the expansion; Lemma 3.4, (26), pp. 12–13, for the recurrence and vanishing constant-index coefficient.
