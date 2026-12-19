# Rational irreducibility of the binomial truncation in the cubic range

Let $k,n$ be positive integers with $2k\le n<(k+1)^3$. Form the rational polynomial

$$
P_{n,k}(X)=\sum_{j=0}^k\binom nj X^j\in\mathbb Q[X].
$$

Here the ordinary binomial coefficients are mapped from $\mathbb N$ to $\mathbb Q$. Then $P_{n,k}$ is irreducible in $\mathbb Q[X]$, so it cannot be written as a product of two positive-degree polynomials in that ring.

## Depends on

- [The initial terms of a binomial expansion over the rationals](binomial-truncation-over-the-rationals.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Coefficients of the translated binomial truncation](coefficients-after-subtracting-one.md)
- [Irreducibility with small prime divisors in the multipliers](irreducibility-with-small-prime-multipliers.md)
- [Finite cases for the unmodified binomial truncation](finite-cases-for-the-original-binomial-coefficients.md)

## Related results

- [Dumas irreducibility criterion](../irreducible-of-dumas-padic-criterion.md), for a different test using a single Newton polygon edge.

## Sources

- S. K. Khanduja, R. Khassa and S. Laishram, [*Some irreducibility results for truncated binomial expansions*](https://doi.org/10.1016/j.jnt.2010.08.004), *Journal of Number Theory* **131** (2011), no. 2, 300–308 (not read; unverified). In the [arXiv version read](https://arxiv.org/pdf/1306.0758v1), 4 June 2013, §1, p. 1 and (1)–(2), Theorems 1.1–1.2, p. 2; §5, p. 11.
- Mathlib, [`Polynomial.taylor_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Taylor.lean#L37-L43), [`Polynomial.taylorEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Taylor.lean#L194-L211) and [`MulEquiv.irreducible_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Irreducible/Lemmas.lean#L79-L84), for translation by a constant and preservation of irreducibility.
