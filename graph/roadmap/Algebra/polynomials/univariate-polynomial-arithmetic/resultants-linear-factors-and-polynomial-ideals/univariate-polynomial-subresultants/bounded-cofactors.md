# A subresultant has a polynomial combination with bounded cofactor degrees

Let $R$ be a unique factorization domain and let $f,g\in R[X]$ have degrees $m,n$ with $m,n>0$. For $0\le d<\min(m,n)$ there are $u,v\in R[X]$ such that

$$
S_d(f,g)=uf+vg,\qquad \deg u<n-d,\qquad \deg v<m-d,
$$

where the zero polynomial has degree $-\infty$. The bound on the multiplier of $f$ uses the degree of $g$, and conversely.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)

## Proof depends on

- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Expansion

The source works over a unique factorization domain, a notion to supply beyond the domain article. Its proof needs cofactor expansion down the polynomial column and the placement of the shifts in the two blocks (Brown–Traub, §5, (4)–(5)).

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), *Journal of the ACM* 18 (October 1971), 505–514, §3, p. 506 for the coefficient domain and degree of zero; §5, pp. 507–508, (4)–(5), for both cofactor bounds.
