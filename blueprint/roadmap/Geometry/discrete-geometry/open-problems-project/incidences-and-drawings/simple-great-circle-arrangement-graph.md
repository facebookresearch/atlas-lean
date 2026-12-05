# Arrangement graph of simple great circles

Let $n\ge 3$ and let $P_1,\ldots,P_n$ be distinct planes through the origin in $\mathbb R^3$. Put $C_i=P_i\cap S^2$, where $S^2$ is the unit sphere, and assume no point of $S^2$ belongs to three of the $C_i$. The arrangement graph has the crossing points as vertices. Each closed arc between successive crossings on a circle gives one edge, with that circle and arc specifying the edge. Equivalently, the interiors of these arcs are the connected components of each circle with its crossings removed. The graph is simple and $4$-regular, with $2\binom n2$ vertices. The complementary regions are not its vertices.

## Depends on

- [Great circles as plane sections](../../../riemannian-geometry/geodesics-of-the-round-sphere/great-circle-set.md)

## Proof depends on

No additional graph prerequisites.

## Why it is simple and 4-regular

Two distinct planes through the origin meet in a line, so each pair gives exactly two antipodal crossings. No triple concurrence makes those crossings distinct across pairs. At each crossing, two circles each supply two arcs, one in each direction. Each circle has $2(n-1)\ge 4$ distinct crossings, so the arcs on it have distinct endpoints and no two have the same pair of endpoints.

Arcs on different circles could have the same endpoints only if those endpoints were the two antipodal common crossings. Each of the two open semicircles between those points contains a crossing with a third circle: the two crossings with that third circle are antipodal and not endpoints. Thus neither semicircle is a successive arc. This argument needs $n\ge 3$: with two great circles the four embedded semicircles are parallel edges between the same two vertices; forgetting multiplicities then gives only a single adjacency.

## Sources

- [The Open Problems Project, Problem 44](https://topp.openproblem.net/p44), “Statement,” entry revised 28 August 2002.
- M.-K. Chiu, S. Felsner, M. Scheucher, F. Schröder, R. Steiner and B. Vogtenhuber, “Coloring circle arrangements: New 4-chromatic planar graphs,” *European Journal of Combinatorics* **121** (2024), 103839. [arXiv:2205.08181v1](https://arxiv.org/abs/2205.08181v1), §1, p. 2, for the arrangement graph and simplicity convention. The antipodal and adjacency details above specialize that definition to great circles.
