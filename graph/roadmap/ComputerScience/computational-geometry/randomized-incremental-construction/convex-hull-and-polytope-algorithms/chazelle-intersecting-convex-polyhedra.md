# Chazelle's linear-time intersection of convex polyhedra

Two convex polytopes in three-space, each given by vertex coordinates and a standard boundary representation, can be intersected in time linear in their total number of vertices; the convex hull of their union is obtained within the same time.

**Theorem (Chazelle, 1992).** Running times are in the real RAM model (exact arithmetic on real numbers at unit cost) (arithmetic operations and comparisons). Let $P, Q \subset \mathbb{R}^3$ be compact convex polytopes with nonempty interiors and $n$ vertices in total, each given in a *standard representation*: the coordinates of its vertices together with a boundary incidence structure (such as a doubly connected edge list or a quad-edge structure) that allows constant-time navigation between adjacent vertices, edges and facets. There is a deterministic algorithm that in $O(n)$ time decides which of three cases holds: $P \cap Q = \emptyset$; $P \cap Q \ne \emptyset$ but the interiors of $P$ and $Q$ are disjoint (boundary-only contact, for example two cubes sharing a face, an edge or a vertex); or the interiors intersect. In the third case it outputs a standard representation of the polytope $P \cap Q$, and in every case it outputs a standard representation of $\operatorname{conv}(P \cup Q)$.

The coordinates are essential: a face lattice alone does not determine whether two polytopes meet. The paper restricts its exposition to bounded polytopes and assumes $P$ and $Q$ in relative general position (no facet of one coplanar with a facet of the other, no edge of one collinear with an edge of the other, no vertex of one on the boundary of the other), stating that the unbounded case and the removal of this assumption are routine; the boundary-only contact case is handled separately as described below.

## Expansion

First solve, in linear time by linear programming in fixed dimension (Megiddo), the program maximizing $t$ over $(x, t)$ subject to $x$ lying at distance at least $t$ inside every facet plane of $P$ and of $Q$ (facet normals normalized). Its optimum $t^*$ is positive iff the interiors meet, zero iff $P \cap Q \ne \emptyset$ with disjoint interiors, and negative iff $P \cap Q = \emptyset$; for $t^* \le 0$ the optimal dual solution yields a plane $\Pi$ separating $P$ and $Q$, strictly if $t^* < 0$. In the boundary-only case $P \cap Q = (P \cap \Pi) \cap (Q \cap \Pi)$ is the intersection of two faces of dimension at most two lying in $\Pi$, computed in linear time in the plane; for $t^* > 0$ the optimal $x$ is a common interior point. In the disjoint and boundary-only cases $\operatorname{conv}(P \cup Q)$ is obtained by the linear-time wrapping merge of two hulls separated by the plane $\Pi$. Only when the interiors meet is the common interior point used, for the polar construction: take the polars $P^{\circ}, Q^{\circ}$ about the common interior point; $\operatorname{conv}(P \cup Q)$ is the polar of $P^{\circ} \cap Q^{\circ}$ and conversely. Build Dobkin–Kirkpatrick hierarchies of $Q$ in primal and dual space, compatible three-dimensional triangulations called the shield (Lemma 2.1), and keep only a constant number $k$ of outer layers (the $k$-shield). The algorithm traces the edges of $P$ through the primal shield of $Q$ while inside $Q$ and through the dual shield (sequences of pivoting planes) while outside (broadcasting); when it reaches the innermost kept layer it recurses on $P$ against that layer, switching the roles of the polytopes. This gives $T(n) = 4T(n/5) + O(n)$, so $T(n) = O(n)$ (Theorem 3.5).

Key unstated prerequisites needed before this node is ready for formalization:

- Polarity about a common interior point exchanging intersection and convex hull of the union
- Dobkin–Kirkpatrick hierarchies in primal and dual space assembled into compatible triangulations (shields, Lemma 2.1)
- Linear-time detection of intersection, boundary-only contact and a common interior point by fixed-dimensional linear programming
- Navigation of polygonal curves and pivoting plane sequences through a shield, and the recurrence $T(n) = 4T(n/5) + O(n)$

## Depends on

None.

## Proof depends on

- [Dobkin–Kirkpatrick hierarchical representation of convex polyhedra](dobkin-kirkpatrick-polyhedral-hierarchy.md)

## Sources

- B. Chazelle, "An optimal algorithm for intersecting three-dimensional convex polyhedra", *SIAM Journal on Computing* 21(4) (1992), 671–696, [https://doi.org/10.1137/0221041](https://doi.org/10.1137/0221041) (Theorem 3.5; Sections 2 and 3).
