# Logarithmic line-stabbing on a dynamic planar convex hull

Is there a data structure that maintains a finite set $S$ of points of $\mathbb{R}^2$ under insertions and deletions, allowed whatever $S$ is, degenerate sets included, such that, over any sequence of operations starting from the empty set and with $n$ the number of points before each operation, insertions and deletions of points and [line-stabbing queries](queries-on-a-dynamic-planar-convex-hull.md), asked while $S$ has at least three points not all on one line, each take $O(\log(n+2))$ [amortized](../../../data-structures/amortized-persistent-and-concurrent-structures/amortized-analysis/amortized-cost.md) time, where time is measured, as this page's convention, on the unit-cost [real RAM](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md), whose operations on real numbers are exact arithmetic and comparisons? The same question with $O(\log(n+2))$ worst-case bounds for each of these operations is stronger. This is a specialization of TOPP 12's question, which the Remarks quote.

A line-stabbing query must return the edges of the hull that the line intersects. For deciding only whether the line meets the hull, two extreme-point queries suffice, which [the Brodal–Jacob structure](dynamic-planar-convex-hull-with-logarithmic-amortized-updates.md) supports in logarithmic time; that structure gives no bound for line-stabbing queries.

## Depends on

- [Queries on a dynamic planar convex hull](queries-on-a-dynamic-planar-convex-hull.md)
- [Amortized cost of an operation](../../../data-structures/amortized-persistent-and-concurrent-structures/amortized-analysis/amortized-cost.md)
- [Real RAM, the Real 3SUM hypothesis and the Real APSP hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed reads: "Can a planar convex hull be maintained to support both dynamic updates and queries in logarithmic time? More precisely, is there a data structure supporting insertions and deletions of points and supporting various queries about the convex hull of the current set of $n$ points, all in $O(\log n)$ time per operation?", among them "A *line-stabbing query* asks to find the two edges of the convex hull (if any) that intersect a given line." (Statement). After Brodal and Jacob, it remains open "whether logarithmic bounds can be achieved (amortized or worst case) for line-stabbing queries" (Status/Conjectures). Overmars and van Leeuwen's paper "describes a data structure supporting insertions and deletions in $O(\log^2 n)$ worst-case time and all types of queries described above in $O(\log n)$ worst-case time" (Partial and Related Results). Brodal and Jacob write: "It is also unclear if other queries (like the segment of the convex hull intersected by a line) can also be achieved in $O(\log n)$ time." (Section 8).

## Sources

- [The Open Problems Project, problem 12](https://topp.openproblem.net/p12), source file `Problems/P.000012` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- G. S. Brodal and R. Jacob, "Dynamic planar convex hull", *Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer Science* (FOCS 2002), 617–626, doi:[10.1109/SFCS.2002.1181985](https://doi.org/10.1109/SFCS.2002.1181985); author copy at <https://cs.au.dk/~gerth/papers/focs02.pdf>: abstract (extreme-point queries can be used to decide whether a given line intersects the convex hull) and Section 8.
- R. Jacob, *Dynamic Planar Convex Hull*, PhD dissertation, University of Aarhus, BRICS Dissertation Series DS-02-3, 2002, <https://www.brics.dk/DS/02/3/BRICS-DS-02-3.pdf>: Section 2.1.1 (the dissertation's model of computation is the unit-cost real RAM) and Section 2.1.2 (its algorithms are formulated for an order-$k$ branching pointer machine, which the real RAM simulates without slowdown), from which this page takes the real RAM as its convention, TOPP fixing no model.
- M. H. Overmars and J. van Leeuwen, "Maintenance of configurations in the plane", *Journal of Computer and System Sciences* 23 (1981), 166–204.
