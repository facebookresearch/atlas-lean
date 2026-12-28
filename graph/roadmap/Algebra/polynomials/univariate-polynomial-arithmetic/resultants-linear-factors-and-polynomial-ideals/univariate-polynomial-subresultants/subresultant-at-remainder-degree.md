# The subresultant at the remainder degree is proportional to the remainder

**Lemma (Brown and Traub, §5, Lemma 1, (13), p. 509).** Let $K$ be a field and let $F,G\in K[X]$ have degrees $m\ge n\ge 1$. Suppose $F=QG+R$ with $Q,R\in K[X]$ and $R\ne 0$ of degree $r<n$. Then the order-$r$ subresultant $S_r(F,G)$ is a nonzero scalar multiple of $R$.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)

## Proof

Use the shifted determinant of order $r$ from (4). For each $0\le t<n-r$, subtract the column associated with $X^tQG$ from the column associated with $X^tF$. Since $\deg Q=m-n$, the subtracted column is a linear combination of the existing columns for $G,XG,\ldots,X^{m-r-1}G$. The operation therefore preserves the determinant and replaces the shifted $F$-columns by shifted $R$-columns.

Put the $G$-columns first, changing the determinant by at most a sign. The shifted $R$-columns are zero in the first $m-r$ rows, where the $G$-columns form a triangular block with diagonal equal to the leading coefficient of $G$. The remaining diagonal block is triangular, with $n-r-1$ entries equal to the leading coefficient of $R$ and final entry $R$. The determinant is therefore $R$ times a sign and a product of nonzero leading coefficients. These are the column operations and diagonal calculation in §5, (17)–(19).

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), *Journal of the ACM* 18 (October 1971), 505–514, §5, (4), pp. 507–508; Lemma 1, (10) and (13), p. 509; proof, (17)–(19), p. 510. Specialize to field coefficients and set $B=-Q$ and $H=R$ in (10).
