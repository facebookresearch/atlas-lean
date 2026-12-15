# Logarithmic line-stabbing on a dynamic planar convex hull

This page asks a specialization of TOPP 12's question, whose formulation is quoted under Remarks: TOPP quantifies over every current planar point set and fixes no model of computation. Here insertions and deletions are allowed whatever the current set is, degenerate sets included, the [queries](queries-on-a-dynamic-planar-convex-hull.md) are those of the linked definitions, asked while the current set has at least three points not all on one line, and, as a convention of this page, time is measured on the unit-cost algebraic [real RAM](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md), following Jacob's dissertation on Brodal and Jacob's structure (Sections 2.1.1–2.1.2: "We use as a model of computation the unit cost (algebraic) real-RAM"; its algorithms are formulated on an order-$k$ branching pointer machine, and "the real-RAM can simulate the order-k branching pointer machine without any slow-down"). With these conventions: is there a data structure that maintains a finite set of points of $\mathbb{R}^2$ under insertions and deletions such that, with $n$ the number of points before the operation, insertions and deletions of points and line-stabbing queries each take $O(\log(n+2))$ [amortized](../../../data-structures/amortized-persistent-and-concurrent-structures/amortized-analysis/amortized-cost.md) time, over any sequence of operations starting from the empty set? The same question with $O(\log(n+2))$ worst-case bounds for each of these operations is stronger.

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
- R. Jacob, *Dynamic Planar Convex Hull*, PhD dissertation, University of Aarhus, BRICS Dissertation Series DS-02-3, 2002, <https://www.brics.dk/DS/02/3/BRICS-DS-02-3.pdf>: Sections 2.1.1–2.1.2 (the model of computation).
- M. H. Overmars and J. van Leeuwen, "Maintenance of configurations in the plane", *Journal of Computer and System Sciences* 23 (1981), 166–204.
