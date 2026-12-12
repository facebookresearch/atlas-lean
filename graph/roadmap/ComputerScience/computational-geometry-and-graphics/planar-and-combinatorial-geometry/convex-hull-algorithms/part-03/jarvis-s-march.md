# Jarvis's march

Let $P$ be a set of $n\ge 3$ planar points with no three collinear, listed by `pts` without repetition. Let $h$ be the number of vertices of the convex hull of $P$. With fuel $n$, the march starts at the least point in $(y,x)$ order, which is a hull vertex. Its output lists all $h$ hull vertices once each. Every cyclic triple turns strictly left, and every input point lies on or to the left of every directed cyclic edge. Counting orientation tests, `jarvisNext` costs at most $n$ for any previous and current points, and the full march costs at most $nh$.

## Expansion

Statement prerequisites:

- [Convex hull of a finite planar point set](../part-01/convex-hull-of-a-finite-planar-point-set.md)
- [Direction of three points](../../orientation-and-segment-intersection-tests/direction.md)

## Sources

- T. M. Chan, "Optimal output-sensitive convex hull algorithms in two and three dimensions", *Discrete & Computational Geometry* 16 (1996), 361–368, <https://doi.org/10.1007/BF02712873>: Section 2, Jarvis's march: $h$ wrapping steps, each taking the point that maximizes the angle at the current vertex, $O(n)$ time per step and $O(nh)$ in total
- R. Seidel, "Convex hull computations", Chapter 26 of *Handbook of Discrete and Computational Geometry*, 3rd ed., J. E. Goodman, J. O'Rourke and C. D. Tóth (eds.), CRC Press, 2017, <https://doi.org/10.1201/9781315119601>: Section 26.4, the planar case: the Jarvis march with running time $O(nM)$
- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 3, "Gift-Wrapping and Jarvis's March"
