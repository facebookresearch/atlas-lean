# Constant units and reduced multivariate polynomial rings

A reduced coefficient ring may have zero divisors, but it has no nonzero nilpotents. Its polynomial rings are again reduced, and their invertible elements are precisely the constant units. Two tests distinguish constant polynomials even over a commutative semiring: absence of variables and vanishing total degree.

## Constants, powers and units

- [Recognizing constant polynomials by the absence of variables](empty-variable-support.md)
- [Recognizing constant polynomials by total degree zero](total-degree-zero.md)
- [Multivariate polynomial rings over reduced rings are reduced](reduced-polynomial-ring.md)
- [The constant-polynomial map reflects units](constants-reflect-units.md)
- [Testing polynomial units over a reduced ring by total degree](unit-test-over-a-reduced-ring.md)
- [The units over a reduced ring are exactly its constant units](constant-units.md)

## General coefficient tests

- [Nilpotence of a polynomial can be tested on its coefficients](https://github.com/facebookresearch/atlas-lean/blob/af8911a76d44985706269e61c88ed8acae3cb2b1/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/nilpotence-by-coefficients.md)
- [Invertibility of a polynomial from its constant and nonconstant coefficients](https://github.com/facebookresearch/atlas-lean/blob/af8911a76d44985706269e61c88ed8acae3cb2b1/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/unit-test-by-coefficients.md)
- [A scalar annihilator for a polynomial zero divisor in several variables](https://github.com/facebookresearch/atlas-lean/blob/af8911a76d44985706269e61c88ed8acae3cb2b1/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/mccoy-in-several-variables.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (3.22), p. 14, for the definition of a reduced ring. The corresponding finite-variable coefficient tests are posed as an exercise in (3.37), p. 15, with solutions (1′)–(2′), p. 172.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [reducedness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Nilpotent.lean#L55-L56) and [unit criteria over reduced rings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Nilpotent.lean#L82-L92).
