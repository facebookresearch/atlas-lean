# Derivative identity for normalized Bessel polynomials

**Lemma (Berg–Vignat, §3.1, (14), p. 5).** For each integer $s\ge 0$, define the real polynomial

$$
q_s(u)=\sum_{r=0}^{s}\frac{2^r s!\,(2s-r)!}{(2s)!\,(s-r)!\,r!}\,u^r.
$$

For every integer $n\ge 1$ and every real $u$, the derivative with respect to $u$ satisfies

$$
q_n'(u)=q_n(u)-\frac{u}{2n-1}q_{n-1}(u).
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over the real numbers.

## Sources

- Christian Berg and Christophe Vignat, [*Linearization coefficients of Bessel polynomials and properties of Student $t$-distributions*](https://doi.org/10.1007/s00365-006-0643-6), *Constructive Approximation* **27** (2008), no. 1, 15–32. Locators in [arXiv:math/0506458v1](https://arxiv.org/pdf/math/0506458v1): (1)–(2), p. 1, for the normalization; §3.1, (14), p. 5, for the derivative identity.
