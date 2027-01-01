# The binomial correction for a prime exponent

Let $R$ be a commutative semiring with identity, $p$ a prime number and $x,y\in R$. Then

$$
(x+y)^p=x^p+y^p+p\sum_{0<i<p}x^i y^{p-i}\left\lfloor\frac{\binom{p}{i}}{p}\right\rfloor.
$$

The sum runs over the integers $1,\ldots,p-1$. The quotient is computed by natural number division.
Both the quotient and the factor $p$ are mapped from the natural numbers to $R$. There is no restriction
on the characteristic of $R$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [add_pow_prime_eq'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Lemmas.lean#L100-L102 "add_pow_prime_eq'").
