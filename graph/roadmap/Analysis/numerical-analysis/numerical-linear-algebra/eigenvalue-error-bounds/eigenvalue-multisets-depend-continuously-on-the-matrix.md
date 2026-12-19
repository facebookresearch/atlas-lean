# Eigenvalue multisets depend continuously on the matrix

Let $n\ge1$ and let $A=(a_{ij})$ be an $n\times n$ complex matrix. For every $\varepsilon>0$ there is $\delta>0$, depending on $A$ and $\varepsilon$, such that for every $n\times n$ complex matrix $B=(b_{ij})$ with

$$\max_{1\le i,j\le n}|a_{ij}-b_{ij}|<\delta,$$

if $\lambda_1,\ldots,\lambda_n$ and $\mu_1,\ldots,\mu_n$ list the eigenvalues of $A$ and of $B$ with algebraic multiplicity, that is, the roots of the characteristic polynomials $\det(zI-A)$ and $\det(zI-B)$, each repeated as often as its multiplicity, then there is a permutation $\pi$ of $\{1,\ldots,n\}$ with

$$\max_{1\le i\le n}|\lambda_i-\mu_{\pi(i)}|<\varepsilon.$$

The assertion is about matching the two multisets at each pair of matrices, not an ordering of the eigenvalues that is continuous on the space of matrices.

## Remarks

The source's claims beyond the statement above. Li and Zhang (§2, p. 621) state this continuity with the distance between $A$ and $B$ measured in any fixed norm on the space of $n\times n$ complex matrices, and call it eigenvalue topological continuity or matching continuity. In §3 (Example 2, p. 621) they show that it does not give continuous individual eigenvalues: the eigenvalues of the matrix with rows $(0,1)$ and $(t,0)$ are the two square roots of $t$, and no two continuous functions on the open unit disc of the complex $t$-plane list them; compare [A quadratic with holomorphic coefficients but no continuous root labels](../../../complex-analysis/zeros-of-polynomials/a-quadratic-with-holomorphic-coefficients-but-no-continuous-root-labels.md).

## Depends on

- [Characteristic polynomial of an operator](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md): algebraic multiplicity counts a root of this polynomial.

## Proof depends on

- [Coefficients of the characteristic polynomial are signed sums of principal minors](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/charpoly-coeff-eq-sum-minors.md): the characteristic polynomials are monic of degree $n$, and their other coefficients are signed sums of principal minors.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): each minor is a polynomial in the entries, so the coefficients of $\det(zI-B)$ tend to those of $\det(zI-A)$ as the entries of $B$ tend to those of $A$.
- [Roots of a monic polynomial depend continuously on its coefficients in the matching distance](../../../complex-analysis/zeros-of-polynomials/roots-of-a-monic-polynomial-depend-continuously-in-the-matching-distance.md): applied to the two characteristic polynomials.

## Sources

- C.-K. Li and F. Zhang, [*Eigenvalue Continuity and Geršgorin's Theorem*](https://doi.org/10.13001/ela.2019.5179), *Electronic Journal of Linear Algebra* 35 (2019), pp. 619–625, §2, pp. 620–621: the matching metric on multisets of roots, the principal-minor form of the coefficients of the characteristic polynomial, and the resulting continuity of the eigenvalue map on complex matrices with any fixed matrix norm.
