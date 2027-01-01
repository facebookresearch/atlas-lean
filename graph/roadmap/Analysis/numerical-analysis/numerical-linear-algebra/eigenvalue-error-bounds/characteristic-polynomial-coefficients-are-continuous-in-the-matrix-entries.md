# Characteristic polynomial coefficients are continuous in the matrix entries

Let $n\ge1$. For an $n\times n$ complex matrix $M$ write

$$\det(zI-M)=\sum_{k=0}^{n}c_k(M)\,z^k,$$

so that $c_n(M)=1$. Let $A=(a_{ij})$ be an $n\times n$ complex matrix. For every $\eta>0$ there is $\delta>0$ such that every $n\times n$ complex matrix $B=(b_{ij})$ with

$$\max_{1\le i,j\le n}|a_{ij}-b_{ij}|<\delta$$

satisfies $|c_k(A)-c_k(B)|<\eta$ for every $k=0,\ldots,n$.

## Depends on

None.

## Proof depends on

- [Coefficients of the characteristic polynomial are signed sums of principal minors](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/charpoly-coeff-eq-sum-minors.md): the other coefficients, $c_0,\ldots,c_{n-1}$.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): each minor is a polynomial in the matrix entries.

## Expansion

A good expansion starts by comparing the formula for the coefficients with the second source below, Section 1.2. What remains is one deduction from the two results of
Mathlib that are named there, and it can be linked to a public Lean statement once there is one.

## Sources

- Mathlib, `Mathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean`, `Matrix.charpoly_coeff_eq_sum_minors`: the coefficients of the characteristic polynomial as signed sums of principal minors; `Mathlib/Topology/Instances/Matrix.lean`, `Continuous.matrix_det`: the determinant of a matrix with continuous entries is continuous. The statement is derived here from these two results.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press, 2013, Section 1.2 (not read; unverified).
