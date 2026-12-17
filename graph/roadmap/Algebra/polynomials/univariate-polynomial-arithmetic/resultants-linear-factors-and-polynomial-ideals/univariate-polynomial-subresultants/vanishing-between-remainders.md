# Missing subresultant orders at a drop in remainder degree

Let $F_1,\ldots,F_k$ be a polynomial remainder sequence over a unique factorization domain, with $n_i=\deg F_i$. For each $i$ from $3$ through $k$, the subresultants of the original two inputs satisfy

$$
S_j(F_1,F_2)=0\qquad\text{whenever}\qquad n_i<j<n_{i-1}-1.
$$

Both inequalities are strict. In particular the assertion does not include the order immediately below $n_{i-1}$.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)
- [Polynomial remainder sequences up to scalar factors](remainder-sequence.md)

## Proof depends on

- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)
- [Polynomial remainder sequences up to scalar factors](remainder-sequence.md)
- [Bihomogeneity of the subresultant in the two inputs](rescaling-the-inputs.md)

## Expansion

The proof requires the single pseudo-division step for subresultants in Lemma 1 and the iterated comparison, including intervening zero orders, in Lemma 2 (Brown–Traub, pp. 509–511). Neither degree bounds on cofactors nor determinant scaling alone supplies this comparison.

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), *Journal of the ACM* 18 (October 1971), 505–514, §5, Lemmas 1–2, pp. 509–511; Fundamental Theorem, (28), and the remark immediately following it, p. 511.
