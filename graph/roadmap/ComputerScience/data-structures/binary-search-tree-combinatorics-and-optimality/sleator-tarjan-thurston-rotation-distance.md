# Sleator–Tarjan–Thurston: rotation distance between binary trees

Sleator, Tarjan and Thurston proved that any two binary trees with $n$ internal nodes are at rotation distance at most $2n - 6$ for $n \ge 11$, and, via hyperbolic volumes of polyhedra, that this bound is attained for infinitely many $n$.

**Theorem (Sleator–Tarjan–Thurston, 1988).** For $n \ge 1$ let $d(n)$ be the maximum, over pairs of binary trees with $n$ internal nodes (equivalently, over pairs of triangulations of a convex $(n+2)$-gon), of the minimum number of rotations (diagonal flips) transforming one into the other. Then $d(n) \le 2n - 6$ for all $n \ge 11$, and $d(n) = 2n - 6$ for infinitely many $n$. Equivalently, the graph of the $(n-1)$-dimensional associahedron has diameter at most $2n - 6$ for $n \ge 11$, with equality for infinitely many $n$.

## Expansion

The upper bound is combinatorial: a vertex of the polygon of high degree in the union of the two triangulations lets one flip both triangulations toward a common fan with few flips. For the lower bound, a pair of triangulations is glued along the polygon into a triangulated sphere, viewed as the boundary of a polyhedron, and a sequence of flips yields a signed chain of that many tetrahedra whose boundary is this sphere; the tetrahedra may overlap and cancel. Comparing with the maximal volume of polyhedra in hyperbolic space, where ideal regular tetrahedra have maximal volume, shows that suitable polyhedra with nearly maximal volume require about $2n$ tetrahedra.

Key unstated prerequisites needed before this node is ready for formalization:

- Rotations in binary trees and flips in polygon triangulations.
- Triangulations of polyhedra and their relation to flip sequences.
- Volumes of ideal hyperbolic tetrahedra and polyhedra.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. D. Sleator, R. E. Tarjan and W. P. Thurston, “Rotation distance, triangulations, and hyperbolic geometry”, *Journal of the American Mathematical Society* 1(3) (1988), 647–681, [doi:10.1090/s0894-0347-1988-0928904-4](https://doi.org/10.1090/s0894-0347-1988-0928904-4) (main theorem, stated in Section 1).
