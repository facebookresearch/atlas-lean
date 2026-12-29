# Coefficient minors and the degree bound for a subresultant

Let $R$ be a commutative ring with identity and let $f,g\in R[X]$ be nonzero, of degrees $m,n$. Use a proper order $0\le d<\min(m,n)$. For $0\le k\le d$, retain its coefficient columns. Replace the entry $h$ in the last column of each shifted row by the coefficient of $X^k$ in $h$, obtaining a matrix $M_k$ over $R$. Then

$$
S_d(f,g)=\sum_{k=0}^{d}(\det M_k)X^k.
$$

In particular the polynomial is zero or has degree at most $d$. The coefficient at $X^d$ need not be called its leading coefficient unless it is nonzero.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Truncating the last column of a subresultant determinant](truncate-subresultant-column.md)

## Expansion


The [last-column truncation lemma](truncate-subresultant-column.md) removes all powers above $d$ without changing the determinant. The proof still needs the shifted-determinant construction and the last-column linearity step that identifies the coefficient at each $X^k$, for $0\le k\le d$, with $\det M_k$.

## Sources

- Carlos D’Andrea, Hoon Hong, Teresa Krick and Agnes Szanto, [*An Elementary Proof of Sylvester’s Double Sums for Subresultants*](https://arxiv.org/pdf/math/0604418v2), *J. Symbolic Comput.* **42** (2007), 290–297, DOI `10.1016/j.jsc.2006.09.003`. Locators in arXiv:math/0604418v2: §2, p. 2, formula (1) and the column replacement immediately below it.
- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), *Journal of the ACM* 18 (October 1971), 505–514, §5, pp. 507–508, equations (4), (6) and the discussion of the repeated rows, for the coefficient-minor formula at proper orders.
