# Keil–Gutwin Delaunay spanner bound

Let $S$ be a set of $N\ge 3$ points in the plane, not all collinear, with no four points cocircular. Give every edge of its Delaunay triangulation its Euclidean length, and let $\delta_{DT(S)}(p,q)$ be the shortest-path length between $p,q\in S$. For distinct $p,q$,

$$\frac{\delta_{DT(S)}(p,q)}{\lVert p-q\rVert}
  \le \frac{2\pi}{3\cos(\pi/6)}
  = \frac{4\pi\sqrt{3}}{9}
  \approx 2.418.$$

Consequently the Delaunay triangulation is a $4\pi\sqrt{3}/9$-spanner of $S$.

## Depends on

- [Delaunay triangulation](delaunay-triangulation.md)
- [Existence and uniqueness of the Delaunay triangulation](existence-and-uniqueness-of-the-delaunay-triangulation.md)
- [Geometric spanner](../well-separated-pair-decompositions/geometric-spanner.md)

## Proof depends on

- [Upper-arc bound for Delaunay path lengths](upper-arc-bound-for-delaunay-paths.md)

## Sources

- J. Mark Keil and Carl A. Gutwin, [“Classes of Graphs Which Approximate the Complete Euclidean Graph”](https://link.springer.com/content/pdf/10.1007/BF02187821.pdf), *Discrete & Computational Geometry* 7 (1992), 13–28: §2, Theorem 1, pp. 18–21 (the stretch-ratio upper bound); Lemma 1, pp. 15–18 (the upper-arc prerequisite).
- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 12, “Spanner Properties” (the same constant, credited to Keil and Gutwin).
