# Worst-case logarithmic updates on a dynamic planar convex hull

Is there a data structure that maintains a finite set $S$ of points of $\mathbb{R}^2$ under insertions and deletions, allowed whatever $S$ is, degenerate sets included, such that, over any sequence of operations starting from the empty set and with $n$ the number of points before each operation, insertions and deletions of points each take $O(\log(n+2))$ worst-case time and [extreme-point, tangent and gift-wrapping queries](queries-on-a-dynamic-planar-convex-hull.md), asked while $S$ has at least three points not all on one line, each take $O(\log(n+2))$ worst-case time, where time is measured, as this page's convention, on the unit-cost [real RAM](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md), whose operations on real numbers are exact arithmetic and comparisons? This is a specialization of TOPP 12's question, which the Remarks quote.

With amortized bounds for the updates, the answer is yes ([Dynamic planar convex hull with logarithmic amortized updates](dynamic-planar-convex-hull-with-logarithmic-amortized-updates.md)). The question asks whether every update can be done in logarithmic time in the worst case. It does not ask for line-stabbing queries, which are the subject of [a separate question](logarithmic-line-stabbing-on-a-dynamic-planar-convex-hull.md).

## Depends on

- [Queries on a dynamic planar convex hull](queries-on-a-dynamic-planar-convex-hull.md)
- [Real RAM, the Real 3SUM hypothesis and the Real APSP hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "Can a planar convex hull be maintained to support both dynamic updates and queries in logarithmic time? More precisely, is there a data structure supporting insertions and deletions of points and supporting various queries about the convex hull of the current set of $n$ points, all in $O(\log n)$ time per operation?" (Statement). After Brodal and Jacob, "It remains open whether a logarithmic bound can be achieved in the worst case" (Status/Conjectures). Overmars and van Leeuwen's paper "describes a data structure supporting insertions and deletions in $O(\log^2 n)$ worst-case time and all types of queries described above in $O(\log n)$ worst-case time" (Partial and Related Results). Brodal and Jacob write: "It remains open whether a data structure achieving worst-case $O(\log n)$ update times exists." (Section 8), and Jacob: "The main problem remaining open is to achieve the same time bounds as worst-case bounds instead of amortized bounds." (Section 1.7).

## Sources

- [The Open Problems Project, problem 12](https://topp.openproblem.net/p12), source file `Problems/P.000012` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- G. S. Brodal and R. Jacob, "Dynamic planar convex hull", *Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer Science* (FOCS 2002), 617–626, doi:[10.1109/SFCS.2002.1181985](https://doi.org/10.1109/SFCS.2002.1181985); author copy at <https://cs.au.dk/~gerth/papers/focs02.pdf>: Section 8.
- R. Jacob, *Dynamic Planar Convex Hull*, PhD dissertation, University of Aarhus, BRICS Dissertation Series DS-02-3, 2002, <https://www.brics.dk/DS/02/3/BRICS-DS-02-3.pdf>: Section 1.7, Section 2.1.1 (the dissertation's model of computation is the unit-cost real RAM) and Section 2.1.2 (its algorithms are formulated for an order-$k$ branching pointer machine, which the real RAM simulates without slowdown), from which this page takes the real RAM as its convention, TOPP fixing no model.
- M. H. Overmars and J. van Leeuwen, "Maintenance of configurations in the plane", *Journal of Computer and System Sciences* 23 (1981), 166–204.
