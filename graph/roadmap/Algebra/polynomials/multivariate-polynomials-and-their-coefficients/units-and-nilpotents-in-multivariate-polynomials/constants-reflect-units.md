# The constant-polynomial map reflects units

For any commutative ring $R$ with identity and any set $I$, let $C:R\to R[X_i\mid i\in I]$ be the constant-polynomial homomorphism. It reflects invertibility: if $C(r)$ has a multiplicative inverse in the polynomial ring, then $r$ has one in $R$. There is no requirement that $R$ be reduced or local.

## Related results

- [Invertibility of a polynomial from its constant and nonconstant coefficients](https://github.com/facebookresearch/atlas-lean/blob/af8911a76d44985706269e61c88ed8acae3cb2b1/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/unit-test-by-coefficients.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, the finite-variable coefficient test for a polynomial unit is posed as an exercise in (3.37), p. 15; see the solution (2′), p. 172. The reflection statement for $C$ and arbitrary $I$ is the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.instIsLocalHomRingHomC](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Nilpotent.lean#L76 "MvPolynomial.instIsLocalHomRingHomC").
