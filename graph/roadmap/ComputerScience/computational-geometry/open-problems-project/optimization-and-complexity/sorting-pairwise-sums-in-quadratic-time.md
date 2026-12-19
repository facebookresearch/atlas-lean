# Sorting pairwise sums in quadratic time

Given two sets $X$ and $Y$ of $n$ distinct real numbers each, listed in any order, can [their $n^2$ pairwise sums be sorted](sorting-the-pairwise-sums-of-two-lists.md) in $O(n^2)$ time on the [Real RAM](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md), with unit-cost comparison and addition of reals? Sorting them as $n^2$ unrelated numbers takes $O(n^2 \log n)$ time; the question is whether the logarithmic factor can be removed.

The question bounds the running time, every operation counted; for integer inputs see the Remarks. [Quadratically many comparisons suffice](pairwise-sums-can-be-sorted-with-quadratically-many-comparisons.md), but that bound does not count the time spent choosing them.

## Depends on

- [Sorting the pairwise sums of two lists](sorting-the-pairwise-sums-of-two-lists.md)
- [Real RAM, the Real 3SUM hypothesis and the Real APSP hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "Given two sets of numbers, each of size $n$, how quickly can the set of all pairwise sums be sorted?" (TOPP, Statement), and it is "Open." (Status/Conjectures). "The obvious $O(n^2 \log n)$-time algorithm is also the fastest known. There are $\Omega(n^2)$ lower bounds for this problem in various restrictions of the linear decision tree model of computation. The main problem is whether the logarithmic factor can be removed." Fredman's comparison-efficient algorithm "needs exponential time to choose which comparisons to perform! This exponential overhead was reduced to polynomial time by Kahn and Kim and then to $O(n^2\log n)$ by Lambert and Steiger and Streinu. These results imply that no superquadratic lower bound is possible in the full linear decision tree model." (Partial and Related Results, citations omitted). In a refereed account, Gold and Sharir write of deciding whether all elements of $X + Y$ are distinct: "Problem 3 (or its stronger variant of sorting $X + Y$) has special importance … It is a prominent long-standing open problem whether Problem 3 can be solved in $o(n^2 \log n)$ time (see [14])." (ESA 2017, Section 1; their [14] is TOPP). Their model is "a simplified Real RAM model. Real numbers are subject to only two unit-time operations: addition and comparison." (footnote 2). For integer inputs TOPP notes: "If the input consists of $n$ integers between $-M$ and $M$, an algorithm of Seidel based on fast Fourier transforms runs in $O(n + M\log M)$ time. The $\Omega(n^2)$ lower bounds require exponentially large integers." (Partial and Related Results, citation omitted).

## Sources

- [The Open Problems Project, problem 41](https://topp.openproblem.net/p41), source file `Problems/P.000041` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- O. Gold and M. Sharir, "Improved Bounds for 3SUM, k-SUM, and Linear Degeneracy", *25th Annual European Symposium on Algorithms* (ESA 2017), LIPIcs 87, Article 42, doi:[10.4230/LIPIcs.ESA.2017.42](https://doi.org/10.4230/LIPIcs.ESA.2017.42), Section 1 and footnote 2.
