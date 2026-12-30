# The subresultant determinant of two univariate polynomials

Let $f,g\in R[X]$ be nonzero, of degrees $m,n$, over a commutative ring with identity. Take an integer $0\le d<\min(m,n)$. Put $N=m+n-2d$ and $L=m+n-d-1$.

Form a square matrix over $R[X]$ with one row for each polynomial in this ordered list:

$$
X^{n-d-1}f,\ldots,f;\qquad X^{m-d-1}g,\ldots,g.
$$

The first block has $n-d$ rows and the second has $m-d$; a block of size zero is omitted. In the row for $h$, enter the coefficients of $h$ at degrees $L,L-1,\ldots,d+1$ as constants, then enter $h$ itself in the last column. If $N=1$, there are no coefficient columns. The determinant of this $N\times N$ matrix is the order-$d$ **subresultant polynomial**, written $S_d(f,g)$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Degree from the largest exponent](../../degree-from-the-largest-exponent/statement.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [The shifted coefficient block for a subresultant](shifted-coefficient-block.md)

## Proof depends on

None; this is a definition.

## Related results

- [Sylvester matrix of two polynomials](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/sylvester-matrix-of-two-polynomials.md)
- [Resultant as a Sylvester determinant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), *Journal of the ACM* 18 (October 1971), 505–514, §5, pp. 507–508, equation (4), for the convention that coefficients outside their range are zero and for the use of the last row.
- Carlos D’Andrea, Hoon Hong, Teresa Krick and Agnes Szanto, [*An Elementary Proof of Sylvester’s Double Sums for Subresultants*](https://arxiv.org/pdf/math/0604418v2), arXiv:math/0604418v2 (2006), §2, p. 2, formula (1), for the determinant with the shifted polynomials in the last column, restricted here to proper orders.
- Carlos D’Andrea, Hoon Hong, Teresa Krick and Agnes Szanto, *An Elementary Proof of Sylvester’s Double Sums for Subresultants*, Journal of Symbolic Computation 42 (2007), 290–297, DOI `10.1016/j.jsc.2006.09.003` (not read; unverified).
