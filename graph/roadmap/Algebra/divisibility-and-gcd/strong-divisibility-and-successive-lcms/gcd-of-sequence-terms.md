# Strong divisibility in a gcd-domain

Let $R$ be a commutative integral domain in which each pair of nonzero elements admits a
greatest common divisor. Let $a_1,a_2,\ldots$ be a sequence in $R$ with $a_n\ne 0$ for
every positive integer $n$.

The sequence has **strong divisibility** if for every pair of positive integers $m,n$,
writing $g=\gcd(m,n)$, the following holds:

$$
a_g\mid a_m,\qquad a_g\mid a_n,\qquad
\forall d\in R,\quad (d\mid a_m\ \text{and}\ d\mid a_n)\ \Longrightarrow\ d\mid a_g.
$$

The index $g$ is a specific positive integer. In $R$, the condition says that $a_g$ is
*a* greatest common divisor of the two terms. Such an element is determined only up to
multiplication by a unit, so no particular representative is prescribed.

## Depends on

- [The gcd of two positive indices](gcd-of-positive-indices.md)
- [Commutative ring with identity](../../rings-and-fields/commutative-ring-with-identity.md)
- [Domain](../../rings-and-fields/domain.md)
- [Divisibility in a semigroup](../divisibility-in-a-semigroup/statement.md)
- [Association by a unit](../association-by-a-unit/statement.md)

## Proof depends on

None. This is a definition.

## Related results

- [Preservation of greatest common divisors](../../../NumberTheory/integer-sequences/arithmetic-of-sequences/strong-divisibility-sequences/preservation-of-greatest-common-divisors.md) uses natural numbers for both indices and values, including zero.

## Sources

- Andrzej Nowicki, [*Strong divisibility and lcm-sequences*](README.md#sources),
  *American Mathematical Monthly* 122 (2015), [doi:10.4169/amer.math.monthly.122.10.958](https://doi.org/10.4169/amer.math.monthly.122.10.958) (not read; unverified).
  The preprint is arXiv:1310.2416v1 (2013), §1 (not read; unverified).
- Mathlib, `Mathlib/Algebra/GroupWithZero/Associated.lean`, `associated_of_dvd_dvd`, lines 192–193 at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for association by mutual divisibility.
