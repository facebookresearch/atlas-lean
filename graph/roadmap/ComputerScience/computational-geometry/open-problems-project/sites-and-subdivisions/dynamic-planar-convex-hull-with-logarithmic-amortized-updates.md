# Dynamic planar convex hull with logarithmic amortized updates

There is a data structure, with time measured on the unit-cost algebraic [real RAM](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md) as a convention of this page (following Jacob, Sections 2.1.1–2.1.2, whose algorithms are formulated on an order-$k$ branching pointer machine that the real RAM simulates without slowdown), that maintains a finite set of points of $\mathbb{R}^2$ under insertions and deletions such that, with $n$ the number of points before the operation:

- insertions and deletions of points take $O(\log(n+2))$ [amortized](../../../data-structures/amortized-persistent-and-concurrent-structures/amortized-analysis/amortized-cost.md) time each, over any sequence of operations starting from the empty set;
- [extreme-point, tangent and gift-wrapping queries](queries-on-a-dynamic-planar-convex-hull.md) take $O(\log(n+2))$ worst-case time each

(Brodal and Jacob).

## Depends on

- [Queries on a dynamic planar convex hull](queries-on-a-dynamic-planar-convex-hull.md)
- [Amortized cost of an operation](../../../data-structures/amortized-persistent-and-concurrent-structures/amortized-analysis/amortized-cost.md)
- [Real RAM, the Real 3SUM hypothesis and the Real APSP hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/real-hypotheses-and-combinatorial-matrix-multiplication/real-ram-real-3sum-real-apsp-hypotheses.md)

## Expansion

This node states a precise result. A good expansion adds pages for the data structures and lemmas of the source's proof of Theorem 1 and links them under the dependency sections.

## Sources

- G. S. Brodal and R. Jacob, "Dynamic planar convex hull", *Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer Science* (FOCS 2002), 617–626, doi:[10.1109/SFCS.2002.1181985](https://doi.org/10.1109/SFCS.2002.1181985); author copy at <https://cs.au.dk/~gerth/papers/focs02.pdf>: Theorem 1 (insertions and deletions in amortized $O(\log n)$ time, and extreme-point, tangent and neighboring-point queries in $O(\log n)$ time, $n$ being the size of the stored set before the operation) and Section 8 ("It is also unclear if other queries (like the segment of the convex hull intersected by a line) can also be achieved in $O(\log n)$ time").
- R. Jacob, *Dynamic Planar Convex Hull*, PhD dissertation, University of Aarhus, BRICS Dissertation Series DS-02-3, 2002, <https://www.brics.dk/DS/02/3/BRICS-DS-02-3.pdf>: Section 1.5 ("The data structure allows worst-case $O(\log n)$ extreme point, gift-wrapping and tangent queries") and Sections 2.1.1–2.1.2 ("We use as a model of computation the unit cost (algebraic) real-RAM"; "The order-k branching pointer machine is the model for which we formulate our algorithms", which "the real-RAM can simulate … without any slow-down").
- [The Open Problems Project, problem 12](https://topp.openproblem.net/p12), source file `Problems/P.000012` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Status/Conjectures (the data structure of Brodal and Jacob, with insertions and deletions in $O(\log n)$ amortized time and extreme-point, tangent and gift-wrapping queries in $O(\log n)$ worst-case time).
- R. Jacob and G. S. Brodal, "Dynamic planar convex hull", arXiv:1902.11169v1, <https://arxiv.org/abs/1902.11169v1>: abstract (the same bounds).
