# A degree drop forces vanishing for the preceding pair of remainders

Let $R$ be a unique factorization domain, meaning that its nonzero nonunits factor into irreducibles uniquely up to order and unit multiples. A unit is an invertible element, and an irreducible is a nonzero nonunit that is not a product of two nonunits. Let $F_1,\ldots,F_k$ be a polynomial remainder sequence of nonzero polynomials in $R[x]$, with $k\ge 2$ and $n_t=\deg F_t$ for $1\le t\le k$. For every integer $i$ with $3\le i\le k$ and every integer $j$ with $n_i<j<n_{i-1}-1$, the shifted-determinant subresultant $S_j(F_{i-2},F_{i-1})$ is zero.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)
- [Polynomial remainder sequences up to scalar factors](remainder-sequence.md)

## Proof depends on

- [Subresultants in the strict degree gap of one division step](subresultant-single-step-vanishing.md)
- [Bihomogeneity of the subresultant in the two inputs](rescaling-the-inputs.md)

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), Journal of the ACM 18(4) (1971), 505–514, §5, Lemma 2, (23) and its proof, p. 511.
