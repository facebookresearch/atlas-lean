# An interior prime divisor excludes small factor degrees

Let $n\ge k+2\ge 4$ be integers. Take nonzero integers $a_0,\ldots,a_k$ such that every prime divisor of each $|a_j|$ is at most $k$. Write

$$
F_{n,k}(X)=\sum_{j=0}^k a_j(-1)^{k-j}\binom nj\binom{n-j-1}{k-j}X^j.
$$

Let $1\le\ell\le k-1$ be an integer and $p>k$ a prime dividing $n-\ell$. Write $e$ for the exponent of $p$ in $n-\ell$. Assume $\gcd(e,\ell)\le2$ and $\gcd(e,k-\ell)\le2$. For every positive integer $h<k/2$ such that

$$
\ell\notin\{h,2h,k-h,k-2h\},
$$

there is no factor of $F_{n,k}$ of degree $h$ in $\mathbb Q[X]$.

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

Record how the local irreducible factors can be grouped into a rational factor. Enumerate the possible sums of horizontal lengths below $k/2$ when each edge has at most two primitive segments.

## Sources

- S. K. Khanduja, R. Khassa and S. Laishram, [*Some irreducibility results for truncated binomial expansions*](https://doi.org/10.1016/j.jnt.2010.08.004), *Journal of Number Theory* **131** (2011), no. 2, 300–308 (not read; unverified). In the [arXiv version read](https://arxiv.org/pdf/1306.0758v1), 4 June 2013, §1, (1)–(2), p. 2; Theorem 1.3, p. 3, and its proof in §3, p. 7.
