# Two simple prime divisors at noncomplementary indices

Let $n,k$ be positive integers with $n\ge k+2$. Take nonzero integers $a_0,\ldots,a_k$ such that every prime divisor of each $|a_j|$ is at most $k$. Write

$$
F_{n,k}(X)=\sum_{j=0}^k a_j(-1)^{k-j}\binom nj\binom{n-j-1}{k-j}X^j.
$$

Suppose $1\le i<j<k$ with $i+j\ne k$. If there are primes $p,q>k$ with $p\mid n-i$, $p^2\nmid n-i$, $q\mid n-j$ and $q^2\nmid n-j$, then $F_{n,k}$ is irreducible in $\mathbb Q[X]$.

## Depends on

- [Integer multipliers for the translated coefficients](scaled-coefficients-of-the-translated-truncation.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Valuation polygon of a univariate polynomial](valuation-polygon-of-a-univariate-polynomial.md)
- [Newton slopes of a product over a valued field](slopes-of-a-product-over-a-valued-field.md)
- [Factorization by slopes over the p-adic field](padic-factorization-by-valuation-slopes.md)
- [Interior prime slopes and local factor degrees](interior-prime-slopes-and-factor-degrees.md)
- [Coefficients of the translated binomial truncation](coefficients-after-subtracting-one.md)

## Expansion

Record preservation of factor degrees on extension from $\mathbb Q$ to $\mathbb Q_p$ and $\mathbb Q_q$. Compare the two possible degree pairs for a rational factorization.

## Sources

- S. K. Khanduja, R. Khassa and S. Laishram, [*Some irreducibility results for truncated binomial expansions*](https://doi.org/10.1016/j.jnt.2010.08.004), *Journal of Number Theory* **131** (2011), no. 2, 300–308 (not read; unverified). In the [arXiv version read](https://arxiv.org/pdf/1306.0758v1), 4 June 2013, §1, (1)–(2), p. 2; Proposition 2.2(iii), pp. 5–6, and Corollary 2.3, p. 6.
