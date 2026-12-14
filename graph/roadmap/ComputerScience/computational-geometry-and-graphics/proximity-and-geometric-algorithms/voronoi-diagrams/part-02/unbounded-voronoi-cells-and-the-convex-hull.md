# Unbounded Voronoi cells and the convex hull

Let $P$ be a set of $n \ge 2$ sites in $\mathbb{R}^2$ and $\operatorname{conv}(P)$ its convex hull, the set of convex combinations of points of $P$. The Voronoi cell $V(p)$ of a site $p \in P$ is unbounded if and only if $p$ lies on the boundary of $\operatorname{conv}(P)$ in $\mathbb{R}^2$. When the sites lie on one line, $\operatorname{conv}(P)$ is a segment equal to its own boundary and every cell is unbounded.

## Depends on

- [Voronoi diagram of a planar point set](../part-01/voronoi-diagram.md)

## Sources

- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 11, "Properties of the Voronoi diagram", item "Convex hull"
- F. Aurenhammer, "Voronoi diagrams — a survey of a fundamental geometric data structure", *ACM Computing Surveys* 23(3), 1991, p. 347: the region count, the unbounded regions of sites on the convex hull boundary, and the bounds on edges and vertices from Euler's relation
