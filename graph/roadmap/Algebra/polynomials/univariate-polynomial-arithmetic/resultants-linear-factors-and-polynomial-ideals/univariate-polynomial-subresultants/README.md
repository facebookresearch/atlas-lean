# Univariate polynomial subresultants

The resultant gives one scalar. Higher orders keep polynomial information from progressively shorter blocks of shifted coefficients. Over a field the first nonzero proper order records the degree of the common divisor and supplies that divisor up to normalization; the exact-divisibility case is treated separately below.
- [Subresultants below the remainder degree in one division step](subresultant-single-step-comparison.md)
- [Subresultants in the strict degree gap of one division step](subresultant-single-step-vanishing.md)
- [A degree drop forces vanishing for the preceding pair of remainders](subresultant-consecutive-pair-vanishing.md)
- [Comparison of an input subresultant with one from a later remainder pair](subresultant-iterated-comparison.md)
- [The shifted coefficient block for a subresultant](shifted-coefficient-block.md)

## Determinants and coefficients

- [The subresultant determinant of two univariate polynomials](shifted-determinant.md)
- [Coefficient minors and the degree bound for a subresultant](coefficient-minors.md)
- [A subresultant has a polynomial combination with bounded cofactor degrees](bounded-cofactors.md)
- [Bihomogeneity of the subresultant in the two inputs](rescaling-the-inputs.md)

## Remainders and the common divisor

- [Polynomial remainder sequences up to scalar factors](remainder-sequence.md)
- [Missing subresultant orders at a drop in remainder degree](vanishing-between-remainders.md)
- [The first nonzero proper subresultant recovers the polynomial gcd](first-nonzero.md)

## Related results

- [Resultant as a Sylvester determinant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)
- [The rank of stacked Bézout matrices gives the degree of a polynomial gcd](https://github.com/facebookresearch/atlas-lean/blob/8a28fbd8b2f686287251f9f8511f3eecfa197147/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/bezout-matrices-and-polynomial-gcds/stacked-rank.md)
- [Truncating the last column of a subresultant determinant](truncate-subresultant-column.md)
- [The subresultant at the remainder degree is proportional to the remainder](subresultant-at-remainder-degree.md)
- [Rescaling the column blocks of the subresultant matrix](rescaling-subresultant-column-blocks.md)

## Sources

- W. S. Brown and J. F. Traub, [*On Euclid’s Algorithm and the Theory of Subresultants*](https://iiif.library.cmu.edu/file/Traub_box00027_fld00059_bdl0001_doc0001/Traub_box00027_fld00059_bdl0001_doc0001.pdf), *Journal of the ACM* 18 (October 1971), 505–514, §§3, 5, pp. 506–511.
- Carlos D’Andrea, Hoon Hong, Teresa Krick and Agnes Szanto, [*An Elementary Proof of Sylvester’s Double Sums for Subresultants*](https://arxiv.org/pdf/math/0604418v2), *J. Symbolic Comput.* **42** (2007), 290–297, DOI `10.1016/j.jsc.2006.09.003`. Locators in arXiv:math/0604418v2: §2, p. 2, (1) and the following column operation.
