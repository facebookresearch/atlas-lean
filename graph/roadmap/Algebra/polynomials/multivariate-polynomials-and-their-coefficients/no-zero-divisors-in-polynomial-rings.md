# Multiplying nonzero polynomials over a ring without zero divisors

Let $R$ be a commutative ring with identity in which $uv=0$ implies $u=0$ or $v=0$. In $R[X_1,\ldots,X_r]$, the product of any two nonzero polynomials is nonzero.

## Remarks

The [MvPolynomial.instNoZeroDivisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Basic.lean#L193 "MvPolynomial.instNoZeroDivisors") instance allows a commutative semiring and does not require a finite index set for the variables.

## Sources

- R. Gardner, [*Rings of Polynomials and Formal Power Series*](https://faculty.etsu.edu/gardnerr/5410/notes/III-5.pdf), revision of 24 April 2024, Theorem III.5.3(ii), p. 4, the assertion concerning zero divisors.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, (2.3), p. 7, for polynomial rings over domains.
