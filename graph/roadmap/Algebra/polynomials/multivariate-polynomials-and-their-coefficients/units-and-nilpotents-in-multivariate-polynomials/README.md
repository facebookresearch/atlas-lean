# Constant units and reduced multivariate polynomial rings

Let $R$ be a reduced commutative ring with identity and $I$ any set. A polynomial $f\in R[X_i\mid i\in I]$ is invertible if and only if there exists a unit $r\in R$ such that $f=C(r)$, where $C$ includes the coefficients as constant polynomials. This description also applies when $I$ is empty.

## Idea

A nonconstant coefficient of an invertible polynomial must be nilpotent in the commutative setting. When the coefficient ring is reduced this forces such coefficients to vanish.

## Statements

- [The units over a reduced ring are exactly its constant units](constant-units.md)
- [Recognizing constant polynomials by the absence of variables](empty-variable-support.md) — identifies constant polynomials by absence of variables.
- [Recognizing constant polynomials by total degree zero](total-degree-zero.md) — recognizes the same constant condition by degree.
- [Multivariate polynomial rings over reduced rings are reduced](reduced-polynomial-ring.md) — relates nilpotence in the polynomial ring to the coefficient ring.
- [The constant-polynomial map reflects units](constants-reflect-units.md) — reduces the unit test for a constant to the coefficient ring.
- [Testing polynomial units over a reduced ring by total degree](unit-test-over-a-reduced-ring.md) — eliminates nonconstant coefficients using reducedness.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (3.22), p. 14, for the definition of a reduced ring. The corresponding finite-variable coefficient tests are posed as an exercise in (3.37), p. 15, with solutions (1′)–(2′), p. 172.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [reducedness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Nilpotent.lean#L55-L56) and [unit criteria over reduced rings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Nilpotent.lean#L82-L92).
