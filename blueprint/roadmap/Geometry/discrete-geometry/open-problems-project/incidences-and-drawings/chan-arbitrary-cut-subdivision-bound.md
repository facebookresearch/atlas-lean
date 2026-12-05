# Chan's arbitrary-cut subdivision bound

Let $S$ be an arrangement of $n$ continuous $x$-monotone pseudosegments in Chan's model, and assume that every pairwise meeting is a proper crossing in the interiors of both pseudosegments. Then $S$ can be cut into $O(n\log n)$ pieces that together form an extendible family (Chan, Theorem 3.3). A cut removes an infinitesimal neighborhood of a chosen point from each incident segment. The construction can use cut points whose $x$-coordinates are not coordinates of original crossings.

## Proof idea

Build a segment tree on the ordered $x$-endpoints. Each original $x$-interval decomposes into $O(\log n)$ canonical subintervals: at each level there are at most two maximal tree intervals included in the decomposition. Cut each curve at the internal boundaries of its canonical subintervals. This gives $O(\log n)$ pieces per original curve. Canonical subintervals are nested or have disjoint interiors; the cuts use the infinitesimal-neighborhood convention at the boundaries.

In this interval arrangement the left-before-crossing orientation is acyclic (Lemma 3.2). If there were a shortest directed cycle, choose a segment on it with shortest $x$-interval. Its predecessor and successor must both contain that interval, because they cross the chosen segment. Their vertical order at the two ends of the shortest interval is opposite: the predecessor is first below the chosen segment and the successor above it, then the predecessor is above the chosen segment and the successor below it. By continuity and the at-most-one-meeting condition, the predecessor and successor have a crossing oriented from predecessor to successor. The edge shortens the cycle, a contradiction. Lemma 3.1 then gives extendibility.

The estimate counts pieces in this construction. It does not establish a bound for [TOPP 34's distinct original marks](original-intersection-subdivision-question.md) or a theorem for arbitrary nonmonotone arcs.

## Depends on

- [Chan's x-monotone pseudosegment model](chan-x-monotone-pseudosegment-model.md)

## Proof depends on

- [Acyclic crossing orientation characterizes extendibility](acyclic-crossing-orientation-for-extendibility.md)

The proof also uses the canonical interval decomposition by a segment tree and the shortest-cycle shortcut above.

## Sources

- Timothy M. Chan, *On Levels in Arrangements of Curves*, Discrete & Computational Geometry 29 (2003), 375–393; [author manuscript](https://tmc.web.engr.illinois.edu/curve.pdf) dated March 20, 2002, §3, Lemmas 3.1–3.2 and Theorem 3.3, pp. 5–6; preliminary version, FOCS 2000, pp. 219–227.
