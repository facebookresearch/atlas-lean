# Complementary minors of the binomial multiplication and Pascal matrices

Let $1\le k\le n$ be integers and put $m=n-k$. For $0\le s<m$, column $s$ of the
$n\times m$ integer matrix $B$ consists of the coefficients of $X^s(X+1)^k$ in
ascending order of degree. Thus $B_{i,s}=\binom{k}{i-s}$ for $0\le i<n$, with
value zero if $i-s<0$ or $i-s>k$.

Delete rows $0\le j_0<\cdots<j_{k-1}<n$ from $B$, leaving the other rows in their
original order, and call the resulting matrix $A$. Let $P$ be the integer matrix with
$P_{a,r}=\binom{j_a}{r}$ for $0\le a,r<k$, taking this entry to be zero for $r>j_a$.
Then

$$
\det A=\det P.
$$

When $n=k$, $A$ is empty and both determinants are $1$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb Z$.
- [Entries of the infinite Pascal matrix](../../../../Combinatorics/riordan-arrays-transforms/riordan-arrays/pascal-matrix/pascal-entry.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Sign of a product of transpositions](../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-product-of-transpositions.md), for moving the deleted rows to the front in order.
- [Determinant after replacing a row by a linear combination](../../l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/determinant-after-a-row-combination.md), for translation of the coefficient vectors.
- [Hasse differentiation](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/definition.md) and [the Hasse derivative of a monomial](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/monomials.md), for the Taylor coefficients at $-1$.
- [Binomial theorem](../../../../Combinatorics/binomial-coefficients/binomial-sums/binomial-theorem.md), for expansion in powers of $X+1$.

## Expansion

Compare the determinants obtained by adjoining the columns of $X^{j_a}$ before $B$
and reading the coefficients in powers of $X$ or of $X+1$. Track the signs of the row
permutation and of the translated monomials separately.

## Sources

The identity is derived here using the [binomial and determinant conventions](README.md#binomial-minors).
