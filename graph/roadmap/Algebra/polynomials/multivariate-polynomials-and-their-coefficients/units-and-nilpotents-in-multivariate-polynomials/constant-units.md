# The units over a reduced ring are exactly its constant units

Let $R$ be a reduced commutative ring with identity and $I$ any set. A polynomial $f\in R[X_i\mid i\in I]$ is invertible if and only if there exists a unit $r\in R$ such that $f=C(r)$, where $C$ includes the coefficients as constant polynomials. This description also applies when $I$ is empty.

## Related results

- [Testing polynomial units over a reduced ring by total degree](unit-test-over-a-reduced-ring.md)
- [The constant-polynomial map reflects units](constants-reflect-units.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (3.22), p. 14, for the definition of a reduced ring. A test for units in finitely many variables is posed as an exercise in (3.37), p. 15, with solution (2′), p. 172. The characterization by constant units over a reduced base, for arbitrary $I$, is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.isUnit_iff_eq_C_of_isReduced](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Nilpotent.lean#L88 "MvPolynomial.isUnit_iff_eq_C_of_isReduced").
