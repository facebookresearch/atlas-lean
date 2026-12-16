# Orthogonal art gallery theorem

Every orthogonal simple polygon with n vertices can be guarded by the floor of n/4 point guards, and for every n divisible by four this many guards are sometimes necessary.

**Theorem (Kahn, Klawe and Kleitman, 1983).** Call a simple polygon *orthogonal* if each of its edges is horizontal or vertical and any two consecutive edges are perpendicular, so that no vertex is a straight angle; its number of vertices $n$ is then even and at least $4$. Regard the polygon as the closed region $\Pi$ it bounds; a point $x \in \Pi$ *sees* $y \in \Pi$ if the segment $xy$ lies in $\Pi$ (it may run along the boundary). Then there is a set of at most $\lfloor n/4 \rfloor$ points of $\Pi$ such that every point of $\Pi$ is seen by at least one of them. Conversely, for every $n \ge 4$ divisible by $4$ there is an orthogonal polygon with $n$ vertices that is not guarded by any $n/4 - 1$ points.

## Expansion

*Convex quadrilateralization.* Kahn, Klawe and Kleitman prove, by induction on the number of vertices, that every orthogonal polygon can be partitioned by pairwise non-crossing diagonals between its vertices into convex quadrilaterals whose vertices are vertices of the polygon (indeed every region bounded by finitely many axis-parallel edges has such a partition). The dual graph of this partition (one node per quadrilateral, adjacent across shared diagonals) is a tree, since each diagonal disconnects the simply connected region.

*Colouring.* Let $G$ be the graph on the polygon's vertices whose edges are the polygon edges, the diagonals used, and both diagonals of every quadrilateral. $G$ is 4-colourable: remove a leaf quadrilateral of the dual tree, which shares one diagonal (two vertices) with the rest, colour the rest by induction, and give the two private vertices of the leaf the two colours not used on the shared diagonal. Every quadrilateral then carries all four colours, so each colour class meets every quadrilateral; a point of a convex quadrilateral sees all of it, and the quadrilaterals cover $\Pi$. A least frequent colour class has at most $\lfloor n/4 \rfloor$ vertices and guards $\Pi$. *Lower bound.* A comb with $n/4$ thin rectangular teeth has $n$ vertices, and the far ends of distinct teeth cannot be seen from a common point, so $n/4$ guards are needed.

Key unstated prerequisites needed before this node is ready for formalization:

- Existence of convex quadrilateralizations of orthogonal polygons by diagonals
- The dual graph of a partition of a simple polygon by diagonals is a tree
- Four-colouring of the quadrilateralization graph by leaf removal, as in Fisk's proof of Chvátal's theorem
- Comb-shaped orthogonal polygons for the lower bound

## Depends on

- [Chvátal's art gallery theorem](../../../computational-geometry/polygons-and-triangulations/chvatal-s-art-gallery-theorem.md)
- [Three-colorability of polygon triangulations](../../../computational-geometry/polygons-and-triangulations/three-colorability-of-polygon-triangulations.md)
- [The comb polygons need ⌊n/3⌋ guards](../../../computational-geometry/polygons-and-triangulations/the-comb-polygons-need-n-3-guards.md)

## Proof depends on

- [Chvátal's art gallery theorem](../../../computational-geometry/polygons-and-triangulations/chvatal-s-art-gallery-theorem.md)
- [Three-colorability of polygon triangulations](../../../computational-geometry/polygons-and-triangulations/three-colorability-of-polygon-triangulations.md)
- [The comb polygons need ⌊n/3⌋ guards](../../../computational-geometry/polygons-and-triangulations/the-comb-polygons-need-n-3-guards.md)

## Sources

- J. Kahn, M. Klawe and D. Kleitman, "Traditional galleries require fewer watchmen", *SIAM Journal on Algebraic and Discrete Methods* 4(2) (1983), 194–206, [https://doi.org/10.1137/0604020](https://doi.org/10.1137/0604020) (main theorem and the convex quadrilateralization lemma, stated in the abstract).
