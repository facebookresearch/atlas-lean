# A bounded polynomial combination for each proper subresultant

Let $R$ be a unique factorization domain, that is, a commutative domain whose multiplicative monoid with zero has unique factorization. Let $f,g\in R[X]$ have positive degrees $m,n$, respectively. For each integer $0\le d<\min(m,n)$, the order-$d$ subresultant admits a representation

$$
S_d(f,g)=uf+vg,\qquad u,v\in R[X],\qquad
\deg u<n-d,\quad \deg v<m-d.
$$

The degree of zero is $-\infty$. The bound for the multiplier of $f$ uses the number of shifts in the $f$ block, namely $n-d$; the $g$ block has $m-d$ shifts.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Unique factorization in a commutative monoid with zero](../../../../../RingTheory/factorization-domains/unique-factorization-in-a-monoid-with-zero.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Degree of a polynomial with zero assigned minus infinity](../../degree-with-bottom.md)
- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)

## Proof depends on

- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Expansion of a determinant along a column](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/expand-determinant-along-a-column.md): expand the last column of the shifted determinant.
- [Determinant under a ring homomorphism](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/determinant-under-a-ring-homomorphism.md): the remaining minors have entries in the coefficient ring, viewed as constants.
- [Degree bound for a constant times a power of the variable](../../degree-of-a-constant-times-a-power.md)
- [Degree bound for a finite sum of polynomials](../../degree-of-a-finite-sum.md)

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), *Journal of the ACM* 18 (October 1971), 505–514, §3, p. 506 for the coefficient domain and degree of zero; §5, pp. 507–508, (4)–(5), for both cofactor bounds.
