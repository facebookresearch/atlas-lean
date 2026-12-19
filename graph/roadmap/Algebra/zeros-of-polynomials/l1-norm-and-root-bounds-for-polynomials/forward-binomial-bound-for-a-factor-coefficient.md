# Forward binomial bound for a polynomial factor coefficient

**Lemma (Abbott, §3.1, p. 5).** Let $f\in\mathbb C[X]$ have nonzero constant coefficient and leading coefficient $a_d$, where $d$ is its degree. Let $g(X)=\sum_{i=0}^{\delta}b_iX^i$ be a factor of $f$ of degree $\delta$, with $\lvert b_\delta\rvert\le\lvert a_d\rvert$. If $\rho\ge0$ bounds the modulus of every root of $f$, then for each $0\le i\le\delta$,

$$
\lvert b_i\rvert\le\binom{\delta}{i}\lvert a_d\rvert\rho^{\delta-i}.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb C$.
- [Modulus of a complex number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md).

## Proof depends on

- [Field theory reading route](../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under **2. Splitting fields and algebraic closures (core)**, for splitting $g$ into linear factors over $\mathbb C$.
- [Coefficients of a product of affine linear polynomials](../../polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md), for the comparison with $\lvert b_\delta\rvert(X+\rho)^\delta$. The leading-coefficient hypothesis allows $\lvert b_\delta\rvert$ to be replaced by $\lvert a_d\rvert$ in that comparison.

## Sources

- John Abbott, [*Bounds on factors in $\mathbb Z[x]$*](https://doi.org/10.1016/j.jsc.2012.09.004), *Journal of Symbolic Computation* **50** (2013), 532–563. [arXiv:0904.3057v1](https://arxiv.org/pdf/0904.3057v1), “The Scaling Hypothesis,” pp. 4–5, and §3.1, p. 5, first coefficient comparison.
