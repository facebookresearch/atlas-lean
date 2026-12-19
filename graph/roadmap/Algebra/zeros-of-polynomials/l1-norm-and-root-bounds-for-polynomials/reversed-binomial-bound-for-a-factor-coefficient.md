# Reversed binomial bound for a polynomial factor coefficient

**Lemma (Abbott, §3.1, p. 5).** Let $f(X)=\sum_{j=0}^{d}a_jX^j$ be a complex polynomial of degree $d$, with $a_0\ne0$, and let $f^{\mathrm{rev}}(X)=\sum_{j=0}^{d}a_{d-j}X^j$. Let $g(X)=\sum_{i=0}^{\delta}b_iX^i$ be a factor of $f$ of degree $\delta$, with $\lvert b_0\rvert\le\lvert a_0\rvert$. If $R\ge0$ bounds the modulus of every root of $f^{\mathrm{rev}}$, then for each $0\le i\le\delta$,

$$
\lvert b_i\rvert\le\binom{\delta}{i}\lvert a_0\rvert R^i.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb C$.
- [Modulus of a complex number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md).

## Proof depends on

- [Reversal preserves polynomial factorizations](../../polynomials/irreducibility-criteria-for-integer-polynomials/factorization-of-integer-trinomials-with-prime-p/reversal-preserves-polynomial-products.md), so the reversal of $g$ is a factor of $f^{\mathrm{rev}}$.
- [Forward binomial bound for a polynomial factor coefficient](forward-binomial-bound-for-a-factor-coefficient.md), applied to the reversed factor at index $\delta-i$. Its leading coefficient is $b_0$, the leading coefficient of $f^{\mathrm{rev}}$ is $a_0$, and its coefficient at index $\delta-i$ is $b_i$.

## Sources

- John Abbott, [*Bounds on factors in $\mathbb Z[x]$*](https://doi.org/10.1016/j.jsc.2012.09.004), *Journal of Symbolic Computation* **50** (2013), 532–563. [arXiv:0904.3057v1](https://arxiv.org/pdf/0904.3057v1), “The Scaling Hypothesis,” pp. 4–5; “The Reversal Trick,” p. 5, for the index exchange; and §3.1, p. 5, for the comparison with $\lvert a_0\rvert(RX+1)^\delta$.
