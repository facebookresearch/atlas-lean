# An irreducibility test using common divisors with the mirror

Let $f\in\mathbb Z[X]$ be a unit trinomial, and let $f^\star$ be its mirror. If every polynomial in $\mathbb Z[X]$ dividing both $f$ and $f^\star$ is a unit of $\mathbb Z[X]$, then $f$ is irreducible in $\mathbb Z[X]$. The assumption concerns common factors of the two polynomials; it is not a requirement to exhibit a Bézout identity over $\mathbb Z[X]$.

For a nonzero polynomial $h$ with least and greatest supported exponents $a,b$, its mirror is $h^\star=\sum_{i\in\operatorname{supp} h} [X^i]h\,X^{a+b-i}$; the mirror of zero is zero.

## Related results

- [Integer trinomials with unit coefficients](unit-coefficients.md)
- [The mirror of a trinomial keeps its outer exponents](reflected-exponents.md)
- [Detecting three signed terms in a mirror product](midpoint-test.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.IsUnitTrinomial.irreducible_of_coprime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/UnitTrinomial.lean#L275 "Polynomial.IsUnitTrinomial.irreducible_of_coprime").
