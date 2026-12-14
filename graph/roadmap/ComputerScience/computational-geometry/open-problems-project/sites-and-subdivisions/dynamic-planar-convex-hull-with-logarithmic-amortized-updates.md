# Dynamic planar convex hull with logarithmic amortized updates

There is a data structure for a finite set of points of $\mathbb{R}^2$, with $n$ the current number of points, with the following separate bounds:

- insertions and deletions of points take $O(\log n)$ amortized time each;
- [extreme-point, tangent and gift-wrapping queries](queries-on-a-dynamic-planar-convex-hull.md) take $O(\log n)$ worst-case time each.

The bounds for updates are amortized, not worst case, and the result gives no bound for line-stabbing queries (Brodal and Jacob).

## Depends on

- [Queries on a dynamic planar convex hull](queries-on-a-dynamic-planar-convex-hull.md)
- [Amortized cost of an operation](../../../data-structures/amortized-persistent-and-concurrent-structures/amortized-analysis/amortized-cost.md)

## Proof depends on

The source's proof builds its own data structures (Brodal and Jacob, Section 2); no page of the graph states them yet.

## Sources

- G. S. Brodal and R. Jacob, "Dynamic planar convex hull", *Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer Science* (FOCS 2002), 617–626, doi:[10.1109/SFCS.2002.1181985](https://doi.org/10.1109/SFCS.2002.1181985); author copy at <https://cs.au.dk/~gerth/papers/focs02.pdf>: Theorem 1 (insertions and deletions in amortized $O(\log n)$ time, and extreme-point, tangent and neighboring-point queries in $O(\log n)$ time, $n$ being the size of the stored set before the operation) and Section 8 ("It is also unclear if other queries (like the segment of the convex hull intersected by a line) can also be achieved in $O(\log n)$ time").
- R. Jacob, *Dynamic Planar Convex Hull*, PhD dissertation, University of Aarhus, BRICS Dissertation Series DS-02-3, 2002, <https://www.brics.dk/DS/02/3/BRICS-DS-02-3.pdf>: Section 1.5 ("The data structure allows worst-case $O(\log n)$ extreme point, gift-wrapping and tangent queries").
- [The Open Problems Project, problem 12](https://topp.openproblem.net/p12), source file `Problems/P.000012` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Status/Conjectures (the data structure of Brodal and Jacob, with insertions and deletions in $O(\log n)$ amortized time and extreme-point, tangent and gift-wrapping queries in $O(\log n)$ worst-case time).
- R. Jacob and G. S. Brodal, "Dynamic planar convex hull", arXiv:1902.11169v1, <https://arxiv.org/abs/1902.11169v1>: abstract (the same bounds).
