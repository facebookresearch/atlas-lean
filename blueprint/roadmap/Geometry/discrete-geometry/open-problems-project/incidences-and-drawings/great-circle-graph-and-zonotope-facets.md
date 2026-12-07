# Great-circle crossings and adjacency of zonotope facets

Let $n\ge 3$ and let $v_1,\ldots,v_n\in\mathbb R^3$ be nonzero vectors such that every three are linearly independent. Put $Z=\sum_{i=1}^n[-v_i,v_i]$, the Minkowski sum of the indicated segments, and $C_i=S^2\cap v_i^\perp$. Then $Z$ is three-dimensional and the $C_i$ are a simple great-circle arrangement. In the facet-adjacency graph of $Z$, two distinct facets are adjacent exactly when their intersection is an edge of $Z$. Mapping each crossing $u$ to the face of $Z$ maximizing $x\mapsto u\cdot x$ is a graph isomorphism from the arrangement graph onto this facet-adjacency graph. Each successive arc corresponds to the common edge of the facets at its endpoints.

## Depends on

- [Arrangement graph of simple great circles](simple-great-circle-arrangement-graph.md)
- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md)

## Proof depends on

- [Intersections of faces are faces](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/inter-s-inter-mem-faces.md)

## Proof

The generators span $\mathbb R^3$, and any two are independent. A triple concurrence would give a nonzero vector perpendicular to three independent generators, which is impossible.

Write $F(u)$ for the face maximizing $u\cdot x$. The maximum over a sum of segments is the sum of the separate maxima, and a choice of summands attains it exactly when each summand attains its own maximum. Hence for $u\ne 0$,

$$
F(u)=\sum_{i:\,u\cdot v_i\ne 0}\operatorname{sgn}(u\cdot v_i)v_i
   + \sum_{i:\,u\cdot v_i=0}[-v_i,v_i].
$$

Its dimension is the dimension of the span of the zero-pairing generators. Thus a spherical direction at a crossing gives a facet, and every facet has one outward unit normal, giving the inverse map. A direction in the interior of a successive arc has just one zero pairing and gives an edge. Directions away from the circles give vertices of $Z$, not facets.

For the incidence check, the normal cone of $F(u)$ consists of the vectors $w$ for which every point of $F(u)$ still maximizes $w\cdot x$. By the same separate-maxima criterion, $w\cdot v_i=0$ at the zero pairings of $u$ (both endpoints of those segments must maximize), and $\operatorname{sgn}(u\cdot v_i)(w\cdot v_i)\ge 0$ at the other indices. This is the closure of the corresponding sign cell: for any such $w$, $w+\varepsilon u$ satisfies its strict signs for every $\varepsilon>0$. This describes the arrangement as the normal fan of $Z$.

For an edge $E=F(u)$, the cone meets $S^2$ in the closed successive arc through the direction $u/\lVert u\rVert$. In fact its interior on the circle has exactly the prescribed strict signs, and each sign is constant until the next crossing. The strict sign set is connected, since it is the intersection of the circle with a convex cone lying on one side of at least one strict half-plane; normalizing line segments gives paths within it. The two endpoints are therefore precisely the facet normals whose facets contain $E$. Their intersection is a face containing $E$, and has dimension at most one because they are distinct facets, so that intersection is $E$. Conversely, for adjacent facets their common edge has an exposing direction with one zero pairing, so their normals are the endpoints of that edge's arc. This proves both directions of adjacency.

## Sources

- A. Padrol and E. Philippe, “Sweeps, Polytopes, Oriented Matroids, and Allowable Graphs of Permutations,” *Combinatorica* **44** (2024), 63–123, [doi:10.1007/s00493-023-00062-3](https://doi.org/10.1007/s00493-023-00062-3). [arXiv:2102.06134v3](https://arxiv.org/abs/2102.06134v3), §2.3.1, p. 9, states the normal-fan description for zonotopes immediately before Proposition 2.2. The calculation above gives the facet and edge specialization for these generators.
- [The Open Problems Project, Problem 44](https://topp.openproblem.net/p44), “Statement,” for the motivating zonohedral formulation.
