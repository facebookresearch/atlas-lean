# Biconnected components as classes of edges

Let $G=(V,E)$ be a finite simple undirected graph, possibly disconnected. For an edge
$e \in E$ put

$$
B(e) = \{e\} \cup \{f \in E : \text{some cycle of }G\text{ contains both }e\text{ and }f\}.
$$

A cycle here is a closed walk of at least three edges with no repeated vertex except
for the first and last vertex. The biconnected components of $G$ are the distinct sets
$B(e)$ as $e$ ranges over $E$. A vertex belongs to such a component if it is an endpoint
of one of its edges. Thus an isolated vertex belongs to none, and an edgeless graph has
no components in this sense.

## Depends on

None.

## Proof depends on

None.

## Sources

See [the edge and vertex conventions](README.md#edge-and-vertex-conventions) and the
[reference to Tarjan, §3, Lemma 3, p. 150](README.md#sources) (not read; unverified).
