# Bihomogeneity of the subresultant in the two inputs

Let $f,g$ be polynomials of positive degrees $m,n$ over a unique factorization domain $R$, and let $a,b\in R$ both be nonzero. For each integer $0\le d<\min(m,n)$ one has

$$
S_d(af,bg)=a^{n-d}b^{m-d}S_d(f,g).
$$

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)

## Proof depends on

- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Expansion

Supply the unique factorization domain assumption as in Brown–Traub, §3, and the determinant rule for scaling whole rows. Apply the latter to the two blocks of sizes $n-d$ and $m-d$ in the determinant used for (25).

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), *Journal of the ACM* 18 (October 1971), 505–514, §5, p. 511, (25) and its reference to determinant (4).
