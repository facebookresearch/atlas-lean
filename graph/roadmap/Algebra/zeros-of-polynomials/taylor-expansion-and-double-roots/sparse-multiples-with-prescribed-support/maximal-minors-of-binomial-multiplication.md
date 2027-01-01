# Maximal minors of the binomial coefficient matrix for multiplication by $(X+1)^k$

Let $1\le k\le n$ be integers and put $m=n-k$. Let $B$ be the $n\times m$ integer matrix whose column $s$ lists the coefficients of $X^s(X+1)^k$ in ascending order of degree. Thus for $0\le i<n$ and $0\le s<m$ its entry is $B_{i,s}=\binom{k}{i-s}$, with the binomial coefficient zero when $i-s<0$ or $i-s>k$.

For any $k$ row indices $0\le j_0 < \cdots < j_{k-1} < n$, let $A$ be the square matrix left after deleting those rows of $B$, with the other rows in their original order. Then

$$
\left(\prod_{r=0}^{k-1} r!\right)\det A
=\prod_{0\le a < b < k}(j_b-j_a).
$$

An empty product is $1$. When $n=k$, $A$ is the empty matrix and $\det A=1$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for coefficient vectors.
- [Entries of the infinite Pascal matrix](../../../../Combinatorics/riordan-arrays-transforms/riordan-arrays/pascal-matrix/pascal-entry.md), for binomial coefficients with nonnegative indices.
- [The recursive factorial function](../../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the signed determinant over $\mathbb Z$.

## Proof depends on

- [Complementary minors of the binomial multiplication and Pascal matrices](complementary-pascal-minor.md), to express $\det A$ using the deleted row indices.
- [Vandermonde product for a factorial-scaled Pascal minor](factorial-scaled-pascal-minor.md), to evaluate that determinant after multiplication by the factorials.

## Expansion

Match the ordered deleted rows with the rows of the Pascal minor. Keep the identity
over $\mathbb Z$ without dividing by factorials, including when no rows remain.

## Sources

The determinant formula is derived here. See [Binomial minors](README.md#binomial-minors)
for the conventions and the ordinary Vandermonde determinant.
