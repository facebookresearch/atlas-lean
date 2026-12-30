# Eigenvalue multisets depend continuously on the matrix

Let $n\ge1$ and let $A$ be an $n\times n$ complex matrix. For every $\varepsilon>0$ there is $\delta>0$ such that for any $n\times n$ complex matrix $B$ with

$$\max_{1\le i,j\le n}|a_{ij}-b_{ij}|<\delta,$$

if $\lambda_1,\ldots,\lambda_n$ and $\mu_1,\ldots,\mu_n$ list the eigenvalues of $A$ and $B$ with algebraic multiplicity, then there is a permutation $\pi$ of $\{1,\ldots,n\}$ with

$$\max_{1\le i\le n}|\lambda_i-\mu_{\pi(i)}|<\varepsilon.$$

The assertion is about matching the two multisets at each pair of matrices, not an ordering of the eigenvalues that is continuous on the space of matrices.

## Depends on

None.

## Proof depends on

- [Characteristic polynomial coefficients are continuous in the matrix entries](characteristic-polynomial-coefficients-are-continuous-in-the-matrix-entries.md)
- [Roots of nearby polynomials can be matched within epsilon](../../../complex-analysis/zeros-of-polynomials/roots-of-nearby-polynomials-can-be-matched-within-epsilon.md)

## Expansion

A good expansion starts by checking the statement against the source at the locator below, where the matching is stated for a distance between multisets
and for a matrix norm. The step that remains is the application of the matching of roots to the two characteristic polynomials, with its tolerance for the coefficients.

## Sources

- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §2, pp. 620–621, the matching metric on multisets of roots and its application to the eigenvalue map on complex matrices with any fixed matrix norm (not read; unverified).
