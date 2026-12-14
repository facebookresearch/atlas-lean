# Mohar's linear-time embedding in a fixed surface

Mohar showed that for every fixed surface, orientable or not, there is a linear-time algorithm that either embeds a given graph in the surface or finds a subgraph homeomorphic to a minimal forbidden subgraph, extending linear-time planarity testing to every surface of bounded genus.

**Theorem (Mohar, 1999).** Fix a closed surface $\Sigma$ (orientable or nonorientable) of Euler genus $g \ge 0$. There is a deterministic algorithm that, given a connected simple graph $G$ with $n$ vertices by adjacency lists, in time

$$
O(n),
$$

with the constant depending only on $\Sigma$, either finds an embedding of $G$ in $\Sigma$ or finds a subgraph of $G$ homeomorphic to a minimal forbidden subgraph for embeddability in $\Sigma$ (a graph that does not embed in $\Sigma$ while every proper subgraph does). Since a simple graph with $n \ge 3$ vertices embeddable in $\Sigma$ has at most $3n - 6 + 3g$ edges, an input with more edges is not embeddable; the algorithm then reads only the first $3n - 5 + 3g$ edges, which already form a non-embeddable subgraph, and finds the obstruction in it, so the bound is linear even when the edge lists are long. An embedding is recorded combinatorially by a rotation system with edge signatures, describing a cellular embedding of $G$ in a surface $\Sigma'$ from which $\Sigma$ is obtained by adding handles or crosscaps inside faces ($\Sigma' = \Sigma$ when the embedding is cellular). For a multigraph with $m$ edges including loops and parallel edges, the same holds in time $O(n + m)$, which includes reading the input and reinserting the loops and parallel edges into the rotation system; this cannot be improved to $O(n)$ because the output alone has size $\Theta(n + m)$. For $g = 0$ this is linear-time planarity testing and embedding.

## Expansion

The algorithm proceeds by induction on the Euler genus. It first finds, in linear time, either an embedding in a surface of smaller Euler genus with a suitable subgraph $K$ that can serve as a skeleton (a subdivision of a small graph whose embeddings in $\Sigma$ are few and explicitly enumerable) or an obstruction. For each of the boundedly many embeddings of $K$ in $\Sigma$, the remaining graph decomposes into bridges attached to $K$, and the question becomes an embedding extension problem: whether the bridges can be embedded in the faces of the embedded skeleton. Mohar shows that, after linear-time reductions, this either reduces to embedding extension problems on surfaces of smaller Euler genus (by cutting along a noncontractible cycle of the skeleton) or to planarity-type problems with constraints, solved in linear time; the number of cases depends only on $g$. When every case fails, the failures are combined into a subgraph homeomorphic to a minimal forbidden subgraph; a side result is that such subgraphs have bounded size, which gives a constructive proof that each surface has finitely many minimal forbidden subgraphs. Disconnected inputs are handled component by component with the additional bookkeeping of how the Euler genus and orientability of $\Sigma$ are shared among components, which is not part of the statement above.

Key unstated prerequisites needed before this node is ready for formalization:

- Closed surfaces, Euler genus, cellular embeddings and their combinatorial description by rotation systems with edge signatures, and the passage between cellular and noncellular embeddings by adding handles or crosscaps in faces.
- Euler's formula and the edge bound $m \le 3n - 6 + 3g$ for simple graphs embeddable in a surface of Euler genus $g$.
- Bridges of a subgraph, embedding extension problems, and their reduction to surfaces of smaller Euler genus.
- Minimal forbidden subgraphs and homeomorphic subgraphs as obstructions.
- Linear-time planarity testing and embedding (the base case $g = 0$).

## Depends on

- [Planarity by forbidden minors](../../../GraphTheory/graph-coloring/part-01/four-color-theorem/is-planar.md)
- [Edge and face bounds for planar graphs](../../../GraphTheory/planar-graphs-and-minors/edge-and-face-bounds-for-planar-graphs.md)

## Proof depends on

- [Planarity by forbidden minors](../../../GraphTheory/graph-coloring/part-01/four-color-theorem/is-planar.md)
- [Edge and face bounds for planar graphs](../../../GraphTheory/planar-graphs-and-minors/edge-and-face-bounds-for-planar-graphs.md)
- [Rotation system](../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-rotation-system.md)

## Sources

- B. Mohar, "A linear time algorithm for embedding graphs in an arbitrary surface", SIAM Journal on Discrete Mathematics 12(1) (1999), 6–26, [https://doi.org/10.1137/s089548019529248x](https://doi.org/10.1137/s089548019529248x) (main theorem, stated in the abstract and Section 1: for each fixed surface, a linear-time algorithm that finds an embedding or a subgraph homeomorphic to a minimal forbidden subgraph, with the bounded size of minimal forbidden subgraphs as a side result; the reduction via skeletons, bridges and embedding extension problems in the body).
