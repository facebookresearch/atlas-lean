# Avis–Fukuda reverse-search vertex enumeration

Starting from one known vertex, the vertices of a simple polyhedron given by n inequalities in d variables can be listed without repetition by reversing Bland's pivot rule, at a cost of O(nd) arithmetic operations per vertex and with memory linear in the input.

**Theorem (Avis and Fukuda, 1992).** Arithmetic is exact and unit cost. Let $P = \{x \in \mathbb{R}^d : Ax \le b\}$ with $A \in \mathbb{R}^{n \times d}$, $b \in \mathbb{R}^n$, and suppose a vertex $x_0$ of $P$ is given (so $P$ is nonempty and pointed, and $n \ge d$). Suppose $P$ is *simple* (nondegenerate): every vertex of $P$ satisfies exactly $d$ of the $n$ inequalities with equality. $P$ may be unbounded. Then the $v$ vertices of $P$ can be listed without repetition using $O(nd^2)$ operations for initialization plus $O(nd)$ operations per vertex, that is $O(nd(d + v))$ in total, and $O(nd)$ working space. Dually, if $Q$ is a set of $n$ points in $\mathbb{R}^d$ whose convex hull has the origin in its interior, every facet hyperplane contains exactly $d$ points of $Q$, and one facet is given, then the $f$ facets of $\operatorname{conv} Q$ can be listed in $O(nd(d + f))$ time and $O(nd)$ space.

Finding an initial vertex (or facet) is a linear programming problem and is not included in these bounds; a lower-dimensional point set is first reduced to its affine hull, and a point in the interior of $\operatorname{conv} Q$ (for instance the centroid of $d + 1$ affinely independent points of $Q$) is translated to the origin.

## Expansion

*Initialization.* Let $A_B x \le b_B$ be the $d$ inequalities tight at $x_0$ ($A_B$ is invertible because $x_0$ is a vertex). In the coordinates $y = b_B - A_B x$ the polyhedron becomes $\{y \ge 0,\ A' y \le b'\}$ with $b' \ge 0$ and $x_0$ at the origin, the form used in the source; computing $A'$ costs $O(nd^2)$. The objective *minimize $y_1 + \cdots + y_d$* is bounded below by $0$ on $P$ and attains this value only at the origin, so $x_0$ is the unique optimal vertex even when $P$ is unbounded, and all reduced costs of the initial dictionary are nonzero. (A generic objective would not do: on $[0, \infty)$ the objective $-x$ has no minimizer.)

*Reverse search.* Since $P$ is simple, feasible dictionaries (bases) correspond bijectively to vertices. From every nonoptimal feasible dictionary Bland's least-index rule prescribes a unique pivot; it never follows an unbounded edge because the objective is bounded below, and it is finite, so these pivots form a spanning tree of the feasible dictionaries rooted at the optimum. The algorithm traverses this tree depth first from the root, finding the children of a dictionary by testing candidate reverse pivots (in the nondegenerate case one candidate per column, found by a minimum-ratio test, and checked by recomputing the objective row) at $O(nd)$ cost per dictionary, and returns to the parent by a Bland pivot, so no list of visited vertices is stored. The facet version applies this to the polar polyhedron $\{y : q \cdot y \le 1,\ q \in Q\}$, which is bounded and simple under the stated hypotheses, with the given facet as initial vertex.

Key unstated prerequisites needed before this node is ready for formalization:

- Dictionaries (bases) of a linear system and their basic feasible solutions; in a simple polyhedron feasible bases correspond to vertices
- Finiteness of Bland's least-index rule and uniqueness of its pivot from each nonoptimal feasible dictionary
- The change of coordinates putting the given vertex at the origin with the nonnegativity constraints tight there
- Polarity between facets of a polytope with the origin in its interior and vertices of its polar

## Depends on

- [Minkowski–Weyl decomposition theorem for polyhedra](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md)

## Proof depends on

- [Minkowski–Weyl decomposition theorem for polyhedra](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md)

## Sources

- D. Avis and K. Fukuda, "A pivoting algorithm for convex hulls and vertex enumeration of arrangements and polyhedra", *Discrete & Computational Geometry* 8 (1992), 295–313, [https://doi.org/10.1007/bf02293050](https://doi.org/10.1007/bf02293050) (vertex enumeration with a given initial vertex and the complexity analysis for simple polyhedra and simplicial hulls).
