# Multivariate polynomial rings over reduced rings are reduced

Let $R$ be a reduced commutative ring with identity, meaning that $r^n=0$ for some positive integer $n$ forces $r=0$. For every variable set $I$, the ring $R[X_i\mid i\in I]$ is reduced: if a positive power of a polynomial is zero, the polynomial itself is zero. The coefficient ring need not be a domain.

## Related results

- [Nilpotence of a polynomial can be tested on its coefficients](https://github.com/facebookresearch/atlas-lean/blob/af8911a76d44985706269e61c88ed8acae3cb2b1/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/nilpotence-by-coefficients.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (3.22), p. 14, for the definition of a reduced ring. The finite-variable coefficient test is posed as an exercise in (3.37), p. 15, with solution (1′), p. 172. Reducedness for an arbitrary variable set is the independently checked formal instance.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.instIsReduced](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Nilpotent.lean#L55 "MvPolynomial.instIsReduced").
