# Coefficient bound for roots outside the outer circle

**Lemma (Hughes–Nikeghbali, Theorem 4, (8), p. 5).** Let $N\ge 1$ be an integer and let $P(z)=\sum_{k=0}^{N}a_kz^k$ have complex coefficients with $a_0a_N\ne 0$. Set $S=\sum_{k=0}^{N}|a_k|$. For a real number $0<\rho<1$, let $m_{\mathrm{out}}$ count the roots $z$ of $P$ with $|z|>1/(1-\rho)$, counting each root with its multiplicity. Then, with natural logarithms,

$$
\frac{m_{\mathrm{out}}}{N}\le \frac{\log S-\log|a_N|}{N\rho}.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), specialized to complex coefficients.
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md) specifies the strict radius condition and the coefficient moduli.
- [L1 norm as a sum up to the degree](../l1-norm-eq-sum-range.md) identifies $S$ as the coefficient norm.
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) gives the logarithms of $S$ and $|a_N|$.

## Proof depends on

- [Coefficient bound for roots inside the inner circle](inner-disk-root-count-bound.md) applies to the reversed polynomial $Q(z)=\sum_{k=0}^{N}a_{N-k}z^k$. In the proof of (8), reciprocation identifies the outer count for $P$ with the inner count for $Q$. Reversal keeps the coefficient sum $S$ and makes $a_N$ the constant coefficient.

## Sources

- C. P. Hughes and A. Nikeghbali, [*The zeros of random polynomials cluster uniformly near the unit circle*](https://doi.org/10.1112/S0010437X07003302), *Compositio Mathematica* **144** (2008), no. 3, 734–746. [arXiv:math/0406376v3](https://arxiv.org/abs/math/0406376v3), §2, p. 4 for the strict outer count, and Theorem 4, equation (8) and its proof, p. 5.
