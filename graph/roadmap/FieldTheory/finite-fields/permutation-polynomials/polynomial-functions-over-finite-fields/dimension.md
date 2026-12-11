# Dimension of the reduced polynomial space over a finite field

Let $F$ be a field of $q$ elements and let $I$ be a finite set of variables. In $F[X_i\mid i\in I]$ consider the vector space of polynomials whose exponents in each separate variable are less than $q$. Its dimension over $F$ is the number of points of $F^I$, namely $q^{|I|}$.

For $I=\varnothing$ there is one point, and the vector space consists of constants.

## Sources

- Sudhir R. Ghorpade, [*A Note on Nullstellensatz over Finite Fields*](https://arxiv.org/pdf/1806.09489v2), arXiv:1806.09489v2 (2018), §2.2, p. 3, the monomial basis, dimension and zero-variable convention immediately before Lemma 2.1, with the coefficient field equal to the grid field.
- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On Zeros of a Polynomial in a Finite Grid*](https://arxiv.org/pdf/1508.06020v1), arXiv:1508.06020v1 (2015), §5, p. 12, dimension of the reduced polynomial space on the full finite-field grid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.finrank_R](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L206 "MvPolynomial.finrank_R").
