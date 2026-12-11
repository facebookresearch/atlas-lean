# Polynomials reduced in each variable

Let $K$ be a finite commutative ring with identity and write $q=|K|$. For any index set $I$, the module of **reduced polynomials** consists of the polynomials in $K[X_i\mid i\in I]$ whose nonzero monomials have exponent at most $q-1$ in every variable.

This is a bound on the exponents separately, not on their sum. The index set need not be finite in this definition.

## Sources

- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On Zeros of a Polynomial in a Finite Grid*](https://arxiv.org/pdf/1508.06020v1), arXiv:1508.06020v1 (2015), §2.2, p. 6, definition of reduction relative to a finite grid, taking each coordinate set to be the entire coefficient ring. The pinned definition also permits an arbitrary set of variables.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.R](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L156 "MvPolynomial.R").
