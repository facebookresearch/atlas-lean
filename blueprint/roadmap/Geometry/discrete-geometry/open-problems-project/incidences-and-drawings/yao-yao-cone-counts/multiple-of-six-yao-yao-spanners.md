# Yao–Yao spanners with a multiple of six cones

For every integer $m\ge 6$ and every finite set $P$ of distinct planar points, the undirected graph $YY_{6m}(P)$ is a geometric $11.67$-spanner with Euclidean edge lengths under the following convention. All sites use the same angular grid beginning at the positive horizontal ray. A sector includes its first boundary ray in counterclockwise order and excludes its last. The outgoing Yao choice and the incoming pruning choice use Euclidean distance, taking one minimum when there is a tie.

The subscript is the total number $6m$ of cones; the bound applies starting with $36$ cones, not with $6$. It bounds the length of a shortest path, not the number of hops or the degree.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), using the common half-open sector grid.
- [Geometric spanner](../../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md), with Euclidean edge lengths.

## Proof depends on

- The six-cone Theta graph has stretch at most $2$, as used in Bauer and Damian's Theorem 1.
- [Short Yao–Yao paths for six-cone Theta edges](six-cone-theta-edge-replacement.md), with length at most $5.832$ times the length of the edge replaced.

For sites $u,v$, take a path in the six-cone Theta graph of length at most $2\|u-v\|$. In place of each edge of that path, use the corresponding short path in $YY_{6m}(P)$. Paths can be traversed in either direction and joined at their common endpoints. The joined walk has length at most $2\cdot5.832\|u-v\|\le 11.67\|u-v\|$; removing any repetitions cannot increase its length. The proof uses short paths between the endpoints of Theta edges, not inclusion of the Theta edge set in $YY_{6m}(P)$.

## Sources

- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196; [author version](https://arxiv.org/abs/1206.3628v1), §1.1 (sector convention), Theorem 1 and §3, Theorems 7–8.
- N. Bonichon, C. Gavoille, N. Hanusse, and D. Ilcinkas, [*Connections between Theta-Graphs, Delaunay Triangulations, and Orthogonal Surfaces*](https://doi.org/10.1007/978-3-642-16926-7_25), WG 2010, pp. 266–278, for the six-cone Theta stretch result used by Bauer and Damian.
