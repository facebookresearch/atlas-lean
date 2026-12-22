# Truncating the last column of a subresultant determinant

**Lemma (D’Andrea, Hong, Krick, and Szanto, §2, arXiv p. 2, immediately after (1)).** Let $R$ be a commutative ring with identity, let $f,g\in R[X]$ be nonzero of degrees $m,n$, and let $0\le d<\min(m,n)$. Put $H=m+n-d-1$. List the shifted polynomials in the order $X^{n-d-1}f,\ldots,f,X^{m-d-1}g,\ldots,g$, and let $P$ be the column of these polynomials. For $d+1\le e\le H$, let $C_e$ be the column whose entry in the row of a shifted polynomial $h$ is $[X^e]h$, the coefficient of $X^e$ in $h$. Regard these coefficients as constant polynomials. Let $P_{\le d}$ be the column obtained by retaining only the terms of degrees at most $d$ in each entry of $P$. Then

$$
\det[\,C_H\ \cdots\ C_{d+1}\mid P\,]=\det[\,C_H\ \cdots\ C_{d+1}\mid P_{\le d}\,].
$$

Every shifted polynomial in $P$ has degree at most $H$. Thus subtracting $X^eC_e$ from the last column for each $e=d+1,\ldots,H$ leaves precisely $P_{\le d}$. Each subtraction adds a multiple of a different column to the last column, so it leaves the determinant unchanged.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)

## Proof depends on

- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Sources

- Carlos D’Andrea, Hoon Hong, Teresa Krick and Agnes Szanto, [*An Elementary Proof of Sylvester’s Double Sums for Subresultants*](https://arxiv.org/pdf/math/0604418v2), *J. Symbolic Comput.* **42** (2007), 290–297, DOI `10.1016/j.jsc.2006.09.003`. arXiv:math/0604418v2, §2, p. 2, equation (1) and the displayed replacement of the last column immediately below it.
