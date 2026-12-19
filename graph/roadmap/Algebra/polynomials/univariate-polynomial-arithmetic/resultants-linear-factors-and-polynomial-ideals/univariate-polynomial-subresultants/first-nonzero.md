# The first nonzero proper subresultant recovers the polynomial gcd

Let $K$ be a field and let $f,g\in K[X]$ have degrees $m\ge n\ge1$. Let $D$ be their monic greatest common divisor and put $h=\deg D$. Then $S_j(f,g)=0$ for every $0\le j<h$. If $h<n$, the polynomial $S_h(f,g)$ is a nonzero scalar multiple of $D$; dividing it by its leading coefficient gives $D$. Thus the first nonzero subresultant among the orders $0,\ldots,n-1$ occurs at $h$ in this case. If $h=n$, all those proper orders vanish; the monic gcd is then the monic normalization of $g$.

## Depends on

- [Field](../../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)

## Proof depends on

- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)
- [Polynomial remainder sequences up to scalar factors](remainder-sequence.md)
- [Bihomogeneity of the subresultant in the two inputs](rescaling-the-inputs.md)
- [The subresultant at the remainder degree is proportional to the remainder](subresultant-at-remainder-degree.md)
- [Comparison of an input subresultant with one from a later remainder pair](subresultant-iterated-comparison.md)

## Expansion


Apply the comparison at the remainder degree to the division step that produces the last nonzero remainder. The iterated comparison carries this nonzero scalar relation back to the original pair (§5, p. 511, (27) and (30)). The proof still needs the monic gcd and its invariance under pseudo-division (§3, p. 506), as well as vanishing below the degree of the last remainder, including when the inputs divide exactly at the first step (§5, p. 511, (26) and the argument following (31)).

## Related results

- [The rank of stacked Bézout matrices gives the degree of a polynomial gcd](https://github.com/facebookresearch/atlas-lean/blob/8a28fbd8b2f686287251f9f8511f3eecfa197147/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/bezout-matrices-and-polynomial-gcds/stacked-rank.md)
- [Degree gives Euclidean division over a field](https://github.com/facebookresearch/atlas-lean/blob/2927f7ac04e896c75318a8f8ec0f34e4b10d1f75/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md)

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), *Journal of the ACM* 18 (October 1971), 505–514, §3, p. 506, identification of the last remainder up to scalar, and §5, Fundamental Theorem, (26)–(27), p. 511, specialized to field coefficients.
- Hoon Hong and Jing Yang, [*Subresultant of several univariate polynomials*](https://arxiv.org/pdf/2112.15370v1), arXiv:2112.15370v1 (31 December 2021), the comparison in §1 on p. 2 for the classical two-input result; §3, Remark 7(1), p. 5 for monic normalization. No several-input theorem is asserted here.
