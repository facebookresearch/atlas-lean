# Aronov–Sharir translational motion planning of a convex polyhedron

The free configuration space of a convex polyhedron translating in space among k convex polyhedral obstacles with pairwise disjoint interiors has combinatorial complexity O(nk log k), where n is the total complexity of the Minkowski sums of the obstacles with the reflected robot.

**Theorem (Aronov and Sharir, 1997).** Let $B, A_1, \dots, A_k$ ($k \ge 1$) be compact convex polyhedra in $\mathbb{R}^3$ with nonempty interiors, the obstacles $A_1, \dots, A_k$ having pairwise disjoint interiors. For a translation vector $t$, the translate $B + t$ meets the interior of $A_i$ exactly when $t$ lies in the interior of the convex polyhedron $P_i = A_i \oplus (-B)$, so the *free configuration space* of $B$ is $\mathcal{F} = \mathbb{R}^3 \setminus \bigcup_{i=1}^k \operatorname{int} P_i$. Let $n$ be the total number of vertices, edges and facets of $P_1, \dots, P_k$, and assume, as in the source, that the $P_i$ are in general position with respect to one another. Then the boundary of $\bigcup_i P_i$, which is also the boundary of $\mathcal{F}$, has at most $C\, n k \log(2k)$ vertices, edges and faces in total, for an absolute constant $C$.

For $k = 1$ the bound reduces to $O(n)$; for $k \ge 2$ it is the source's $O(nk\log k)$. The hypotheses that the obstacles have disjoint interiors and that all $P_i$ share the summand $-B$ are essential: for unrelated convex polyhedra no bound of this form holds: $m$ thin plates (flat boxes) parallel to each of the three coordinate planes, crossing as in a grid, have a union with $\Theta(m^3)$ bounded cavities although their total complexity is $O(m)$.

## Expansion

A vertex of $\partial \bigcup_i P_i$ is a vertex of some $P_i$, a crossing of an edge of $P_i$ with a facet of $P_j$, or a common point of facets of three distinct sums; by Euler's formula for the boundary surface, edges and faces are bounded by a constant times the number of vertices plus $n$, so it suffices to count vertices of the last two kinds that lie on the union boundary. The source bounds these, for each fixed $P_i$, through the pattern in which the other sums cut $\partial P_i$, exploiting that $P_i \cap P_j$ is the set of placements in which $B$ meets both of two disjoint obstacles; a divide-and-conquer over the obstacles accounts for the logarithmic factor.

The source complements the upper bound with constructions whose free space has complexity $\Omega(nk\,\alpha(k))$, $\alpha$ the inverse Ackermann function, and gives a randomized algorithm that constructs $\mathcal{F}$ in expected time $O(nk\log k\log n)$, the expectation being over its internal random choices.

Key unstated prerequisites needed before this node is ready for formalization:

- Configuration spaces of translating robots as complements of Minkowski sums $A_i \oplus (-B)$
- Minkowski sums of convex polyhedra: convexity, facet structure and complexity
- Euler's formula for the boundary of a union of polyhedra in general position

## Depends on

- [C-obstacle of a translating robot](../../heuristic-search-and-planning/robot-motion-planning/c-obstacle-of-a-translating-robot-as-a-minkowski/c-obs-translate.md)
- [Minkowski sum of two convex polygons](minkowski-sum-of-two-convex-polygons.md)

## Proof depends on

- [C-obstacle of a translating robot](../../heuristic-search-and-planning/robot-motion-planning/c-obstacle-of-a-translating-robot-as-a-minkowski/c-obs-translate.md)
- [Minkowski sum of two convex polygons](minkowski-sum-of-two-convex-polygons.md)

## Sources

- B. Aronov and M. Sharir, "On translational motion planning of a convex polyhedron in 3-space", *SIAM Journal on Computing* 26(6) (1997), 1785–1803, [https://doi.org/10.1137/s0097539794266602](https://doi.org/10.1137/s0097539794266602) (main theorem, stated in the abstract).
