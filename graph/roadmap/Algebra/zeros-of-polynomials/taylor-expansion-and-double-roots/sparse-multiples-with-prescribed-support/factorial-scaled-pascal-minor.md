# Vandermonde product for a factorial-scaled Pascal minor

Let $k\ge 1$ be an integer and let $0\le j_0<\cdots<j_{k-1}$ be integers. Take rows
$j_0,\ldots,j_{k-1}$ and the first $k$ columns of the Pascal matrix, in increasing
order. The resulting integer matrix $P$ has entries $P_{a,r}=\binom{j_a}{r}$ for
$0\le a,r<k$, with value zero for $r>j_a$. Then

$$
\left(\prod_{r=0}^{k-1} r!\right)\det P
=\prod_{0\le a < b < k}(j_b-j_a).
$$

For $k=1$ the product of differences is empty and both sides are $1$.

## Depends on

- [Entries of the infinite Pascal matrix](../../../../Combinatorics/riordan-arrays-transforms/riordan-arrays/pascal-matrix/pascal-entry.md)
- [The recursive factorial function](../../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), over $\mathbb Z$.

## Proof depends on

- [Rows of successive powers](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/vandermonde-matrices/rows-of-successive-powers.md), at the nodes $j_a$.
- [Determinant after replacing a row by a linear combination](../../l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/determinant-after-a-row-combination.md), applied to the transpose for column operations.
- [Vandermonde determinant](../../l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md), with differences in the given row order.

## Expansion

Identify column $r$ after multiplication by $r!$ with the values of the monic polynomial
$\prod_{h=0}^{r-1}(X-h)$, including the zero entries. Compare these columns with the
power columns by a unit triangular change of basis over $\mathbb Z$.

## Sources

The product formula is derived here. See [Binomial minors](README.md#binomial-minors)
for the conventions and the ordinary Vandermonde determinant.
