# Interior prime slopes and local factor degrees

Let $n\ge k+2\ge4$ be integers. Choose nonzero integers $a_0,\ldots,a_k$ whose prime divisors are at most $k$. Put

$$
F_{n,k}(X)=\sum_{j=0}^k a_j(-1)^{k-j}\binom nj\binom{n-j-1}{k-j}X^j.
$$

For a prime $p>k$ and an integer $1\le\ell<k$, suppose $e=v_p(n-\ell)>0$, with $v_p(p)=1$. Put $d=\gcd(e,\ell)$ and $d'=\gcd(e,k-\ell)$.

The lower valuation polygon, with abscissa $k-j$ for the coefficient of $X^j$, has vertices $(0,e),(k-\ell,0),(k,e)$ and slopes $-e/(k-\ell)$ and $e/\ell$. Over $\mathbb Q_p$ there are two distinct irreducible factors, one of degree divisible by $\ell/d$ and the other of degree divisible by $(k-\ell)/d'$. If $d=d'=1$, the full factorization consists of two nonassociate irreducibles of degrees $\ell$ and $k-\ell$, up to multiplication by a nonzero scalar.

## Depends on

- [Integer multipliers for the translated coefficients](scaled-coefficients-of-the-translated-truncation.md)
- [Valuation polygon of a univariate polynomial](valuation-polygon-of-a-univariate-polynomial.md)
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [Coefficients of the translated binomial truncation](coefficients-after-subtracting-one.md)
- [Valuation of a finite product](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/padic-val-rat-finset-prod.md)
- [Newton slopes of a product over a valued field](slopes-of-a-product-over-a-valued-field.md)
- [Factorization by slopes over the p-adic field](padic-factorization-by-valuation-slopes.md)

## Expansion

Separate the valuation of each coefficient from the lattice-point calculation on the two edges. Record why a segment of either slope with lattice endpoints has horizontal length divisible by the reduced denominator of that slope.

## Sources

- S. K. Khanduja, R. Khassa and S. Laishram, [*Some irreducibility results for truncated binomial expansions*](https://backend.univie.ac.at/fileadmin/user_upload/p_kgrc/Valuation_Theory/sud2011c.pdf), §1, (1)–(2), p. 2, and §2, Proposition 2.2 and proof, pp. 5–6 (author manuscript; publication identified on p. 1). See also [arXiv:1306.0758v1](https://arxiv.org/pdf/1306.0758v1), same locators.
