# Chazelle's deterministic linear-time polygon triangulation

Given a simple polygon $P$ with $n$ vertices in cyclic order, Chazelle's deterministic algorithm computes a triangulation of $P$ in $O(n)$ time. The [horizontal visibility map](horizontal-visibility-map-of-a-simple-polygonal-curve.md) is built for a nonclosed curve; a closed boundary is first made nonclosed by puncturing a little hole in it (§2.4, p. 497). The horizontal visibility map of a polygon, also called its trapezoidal decomposition, is the partition of the polygon obtained by drawing horizontal chords from the vertices, and a triangulation can be derived from it in linear time (pp. 486 and 521).

The input edges are stored in boundary order in a read-only table or doubly linked list; each pointer operation and each constant-size geometric test costs constant time; coordinate degeneracies are removed by symbolic perturbation.

## Depends on

- [Diagonals and triangulations of a simple polygon](diagonals-and-triangulations-of-a-simple-polygon.md)
- [Horizontal visibility map of a simple polygonal curve](horizontal-visibility-map-of-a-simple-polygonal-curve.md)

## Proof depends on

- [Triangulating a trapezoidized simple polygon in linear time](triangulating-a-trapezoidized-simple-polygon-in-linear-time.md)
- [Balanced polygon-cutting theorem](balanced-polygon-cutting-theorem.md)
- [Conformal visibility submaps](conformal-visibility-submaps.md)
- [Size of a $\gamma$-granular conformal visibility submap](size-of-a-gamma-granular-conformal-visibility-submap.md)
- [Lipton–Tarjan planar separator theorem](lipton-tarjan-planar-separator-theorem.md)

## Expansion

This page remains a node until Chazelle's proof is split into source-backed tasks for:

- the *up-phase*, which uses the submap-merging machinery of §3 to construct canonical granular conformal submaps bottom-up and obtains a coarse submap for the whole input curve in total linear time (§4.1, pp. 516–518);
- the *down-phase*, which uses the data structures left by the up-phase to refine that coarse submap to the full visibility map in total linear time (§4.2, pp. 518–521, especially Lemma 4.2).

## Sources

- B. Chazelle, [“Triangulating a Simple Polygon in Linear Time”](https://www.cs.princeton.edu/~chazelle/pubs/polygon-triang.pdf), *Discrete & Computational Geometry* 6 (1991), 485–524 ([publisher copy](https://link.springer.com/content/pdf/10.1007/BF02574703.pdf)): §1, pp. 485–489 (the deterministic linear-time claim, horizontal trapezoidization, and algorithm outline); §2, p. 489 (symbolic perturbation); §2.4, pp. 497–499 (puncturing a closed curve, input representation, and constant-time navigation); §3, pp. 500–516 and §4, pp. 516–521 (the merging machinery and the up- and down-phases); and Theorem 4.3, p. 521 (the linear-time visibility map and triangulation).
- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 5, “Preliminaries” (the linear-time triangulation of a simple polygon, solved by Chazelle in 1991)
