# An irreducibility test using common complex roots with the mirror

Let $f\in\mathbb Z[X]$ be a unit trinomial. Regard $f$ and its mirror $f^\star$ as complex polynomials via the usual coefficient inclusion. If there is no $z\in\mathbb C$ at which both vanish, then $f$ is irreducible in $\mathbb Z[X]$. This is a sufficient condition, not an assertion that every irreducible trinomial passes the test.

## Related results

- [An irreducibility test using common divisors with the mirror](common-divisors.md)
- [Zeros at inverse units under polynomial reversal](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/reciprocal-zeros.md)

## Sources

- Keith Conrad, [*Irreducibility of $x^n-x-1$*](https://kconrad.math.uconn.edu/blurbs/ringtheory/irredselmerpoly.pdf), PDF dated 10 August 2026, Appendix A, Theorem A.1, p. 3, for the rational criterion with $f=X^n+\delta X^m+\epsilon$, $1<m<n$, $2m\ne n$ and signs $\delta,\epsilon$. The pinned sufficient condition is over $\mathbb Z[X]$ for the full unit-trinomial class.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.IsUnitTrinomial.irreducible_of_coprime'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Polynomial/UnitTrinomial.lean#L29 "Polynomial.IsUnitTrinomial.irreducible_of_coprime'").
