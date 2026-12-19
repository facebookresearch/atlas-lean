# Eigenvalue multisets depend continuously on the matrix

Let $n\ge1$ and let $A$ be an $n\times n$ complex matrix. For every $\varepsilon>0$ there is $\delta>0$ such that for any $n\times n$ complex matrix $B$ with

$$\max_{1\le i,j\le n}|a_{ij}-b_{ij}|<\delta,$$

if $\lambda_1,\ldots,\lambda_n$ and $\mu_1,\ldots,\mu_n$ list the eigenvalues of $A$ and $B$ with algebraic multiplicity, then there is a permutation $\pi$ of $\{1,\ldots,n\}$ with

$$\max_{1\le i\le n}|\lambda_i-\mu_{\pi(i)}|<\varepsilon.$$

The assertion is about matching the two multisets at each pair of matrices, not an ordering of the eigenvalues that is continuous on the space of matrices.

## Depends on

None.

## Proof depends on

- [Roots of a polynomial depend continuously on its coefficients](../../../complex-analysis/zeros-of-polynomials/roots-of-a-polynomial-depend-continuously-on-its-coefficients.md)

## Expansion

Establish the coefficient comparison for the two monic characteristic polynomials using continuity of their coefficients as functions of the matrix entries. Formulate the matching of their roots with multiplicity, using disjoint neighborhoods of the distinct roots of the reference polynomial. Follow the matching-continuity formulation in the source; no continuous labeling is needed.

## Sources

- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §2, pp. 620–621, the matching metric on multisets of roots and its application to the eigenvalue map on complex matrices with any fixed matrix norm.
