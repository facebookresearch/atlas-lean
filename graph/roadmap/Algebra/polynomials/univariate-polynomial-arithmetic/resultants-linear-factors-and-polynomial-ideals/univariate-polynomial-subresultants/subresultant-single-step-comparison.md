# Subresultants below the remainder degree in one division step

Let $R$ be a unique factorization domain, meaning that its nonzero nonunits factor into irreducibles uniquely up to order and unit multiples. A unit is an invertible element, and an irreducible is a nonzero nonunit that is not a product of two nonunits. Let $F,G,H,B$ be nonzero polynomials in $R[x]$ with $F+BG=H$. Put $m=\deg F$, $n=\deg G$, and $r=\deg H$, and assume $m\ge n>r$ and $\deg B=m-n$. Write $g$ for the coefficient of $x^n$ in $G$, and use $S_j$ for the shifted-determinant subresultant. For every integer $j$ with $0\le j<r$,

$$
S_j(F,G)=(-1)^{(m-j)(n-j)}g^{m-r}S_j(G,H).
$$

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)

## Proof depends on

None.

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), Journal of the ACM 18(4) (1971), 505–514, §5, Lemma 1, (12), pp. 509–510.
