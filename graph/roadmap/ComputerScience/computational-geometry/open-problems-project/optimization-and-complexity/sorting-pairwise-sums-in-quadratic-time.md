# Sorting pairwise sums in quadratic time

Given two sets $X$ and $Y$ of $n$ distinct real numbers each, listed in any order, can [their $n^2$ pairwise sums be sorted](sorting-the-pairwise-sums-of-two-lists.md) in $O(n^2)$ time on the [Real RAM](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md), with unit-cost comparison and addition of reals? Sorting them as $n^2$ unrelated numbers takes $O(n^2 \log n)$ time; the question is whether the logarithmic factor can be removed.

The question bounds the running time, every operation counted; for integer inputs see the Remarks. [Quadratically many comparisons suffice](pairwise-sums-can-be-sorted-with-quadratically-many-comparisons.md), but that bound does not count the time spent choosing them.

## Depends on

- [Sorting the pairwise sums of two lists](sorting-the-pairwise-sums-of-two-lists.md)
- [Real RAM, the Real 3SUM hypothesis and the Real APSP hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. TOPP 41 distinguishes the comparison count from the running time (Partial and Related Results). For integer inputs, integer convolution gives counts of equal sums, not an explicit permutation of all $n^2$ positions. Gold and Sharir discuss the open question in Section 1 and describe their Real RAM model in footnote 2.

## Sources

- [The Open Problems Project, problem 41](https://topp.openproblem.net/p41), source file `Problems/P.000041` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- O. Gold and M. Sharir, "Improved Bounds for 3SUM, k-SUM, and Linear Degeneracy", *25th Annual European Symposium on Algorithms* (ESA 2017), LIPIcs 87, Article 42, doi:[10.4230/LIPIcs.ESA.2017.42](https://doi.org/10.4230/LIPIcs.ESA.2017.42), Section 1 and footnote 2.
