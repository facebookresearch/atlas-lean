# Equiprojective convex polyhedra with a given number of sides

Let $P\subset\mathbb R^3$ be a full-dimensional convex polytope. Call a unit direction $u$ **admissible** for $P$ if it is not parallel to the plane of any facet. Equivalently, $u\cdot n_f\ne0$ for each outward facet normal $n_f$.

Write $\pi_u(x)=x-(x\cdot u)u$ for orthogonal projection onto $u^\perp$. For an integer $k\ge3$, the polytope $P$ is $k$-**equiprojective** if the boundary polygon of $\pi_u(P)$ has exactly $k$ sides for every admissible $u$. A side is an edge of the projected polygon, not an arbitrary projected edge of $P$. The polytope is **equiprojective** if it is $k$-equiprojective for some $k$.

This definition makes no assertion about the number of sides in an excluded direction.

## Expansion

Statement prerequisites:

- [Face of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-face.md), in dimensions two and three; the facets here are the two-dimensional faces of $P$.

## Sources

- M. Hasan and A. Lubiw, [*Equiprojective polyhedra*](https://doi.org/10.1016/j.comgeo.2007.05.002), *Computational Geometry* 40 (2008), 148–155; also the authors' CCCG 2003 version, pp. 47–50, §1 (definition and convention on directions).
- [The Open Problems Project, problem 76](https://topp.openproblem.net/p76).
