# Voronoi diagram of a planar point set

Mount defines, for points in $\mathbb{R}^d$:

> Throughout, let $\|p - q\| = \left(\sum_{i=1}^{d} (p_i - q_i)^2\right)^{1/2}$ denote the standard Euclidean distance between two points $p, q \in \mathbb{R}^d$. Let $P = \{p_1, p_2, \ldots, p_n\}$ be a set of points in $\mathbb{R}^d$, which we call sites. Define $V_P(p_i)$, called the Voronoi cell, for $p_i$, to be the set of points $q$ in space that are closer to $p_i$ than to any other site, that is,
>
> $$V_P(p_i) = \{q \in \mathbb{R}^d : \|p_i - q\| < \|p_j - q\|, \forall j \neq i\},$$
>
> When $P$ is clear from context, we will omit it and refer to this simply as $V(p_i)$. […] The union of the closure of the Voronoi cells defines a cell complex, which is called the Voronoi diagram of $P$, and is denoted $\mathrm{Vor}(P)$ […].

(Lecture 11, "Voronoi Diagrams and Fortune's Algorithm", p. 67.) The page assumes $d = 2$.

## Remarks

**The source's claims beyond the statement above.** Mount explains why the cells of the Voronoi diagram are convex polyhedra, possibly unbounded (D. M. Mount, *CMSC 754: Computational Geometry*, Lecture 11, pp. 67–68). The points strictly nearer to a site $p_i$ than to another site $p_j$ form the open halfspace $h(p_i, p_j)$ bounded by the perpendicular bisector of $p_i$ and $p_j$, and a point $q$ lies in $V(p_i)$ exactly when it lies in $h(p_i, p_j)$ for every $j \neq i$, so

$$V(p_i) = \bigcap_{j \neq i} h(p_i, p_j)$$

An intersection of convex sets is convex, hence $V(p_i)$ is a convex polyhedron, possibly unbounded.

## Related topics

- [Voronoi cells as intersections of bisector half-planes](voronoi-diagram-eq-i-inter.md)
- [Convexity of the cells](convex-voronoi-diagram.md)
- [Voronoi cells cover the plane](i-union-voronoi-diagram.md)
- [Nearest-site membership](mem-voronoi-nearest-sites-iff.md)
- [Vertex membership by incident cells](mem-voronoi-vertices-iff.md)
- [Edge membership by distances](mem-voronoi-edge-iff.md)
- [Closure of a nonempty Voronoi edge](../part-02/voronoi-closed-edge-eq-inter.md)
- [Finite endpoints of an open Voronoi edge are vertices](../part-02/voronoi-closed-edge-sdiff-subset-vertice.md)

## Sources

- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>, Lecture 11, pp. 67–68.
