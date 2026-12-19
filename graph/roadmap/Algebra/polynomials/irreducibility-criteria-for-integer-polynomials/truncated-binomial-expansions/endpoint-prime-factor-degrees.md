# Factor degrees at a prime dividing the upper endpoint

Let $n\ge k+2\ge4$ be integers. Choose nonzero integers $a_0,\ldots,a_k$ whose prime divisors are at most $k$. Put

$$
F_{n,k}(X)=\sum_{j=0}^k a_j(-1)^{k-j}\binom nj\binom{n-j-1}{k-j}X^j.
$$

Let $p>k$ be prime with $e=v_p(n)>0$, where $v_p(p)=1$. Then every irreducible factor of $F_{n,k}$ in $\mathbb Q_p[X]$ has degree divisible by $k/\gcd(e,k)$.

## Depends on

- [Integer multipliers for the translated coefficients](scaled-coefficients-of-the-translated-truncation.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Coefficients of the translated binomial truncation](coefficients-after-subtracting-one.md)
- [Valuation of a finite product](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/padic-val-rat-finset-prod.md)
- [Valuation polygon of a univariate polynomial](valuation-polygon-of-a-univariate-polynomial.md)
- [Newton slopes of a product over a valued field](slopes-of-a-product-over-a-valued-field.md)
- [Factorization by slopes over the p-adic field](padic-factorization-by-valuation-slopes.md)

## Expansion

Record the single edge with endpoints $(0,e)$ and $(k,0)$ in the leading-term-first convention and the divisibility of the horizontal lengths of its lattice segments.

## Sources

- S. K. Khanduja, R. Khassa and S. Laishram, [*Some irreducibility results for truncated binomial expansions*](https://backend.univie.ac.at/fileadmin/user_upload/p_kgrc/Valuation_Theory/sud2011c.pdf), §1, (1)–(2), p. 2, and §2, Proposition 2.4, p. 6 (author manuscript; publication identified on p. 1). See also [arXiv:1306.0758v1](https://arxiv.org/pdf/1306.0758v1), same locators.
