# Facet paths in connected triangulated surfaces

Let $K$ be a finite simplicial complex whose underlying space is a connected 2-manifold, possibly with boundary. Then $K$ has a facet path. This is a trail in the bipartite incidence graph of triangles and their vertices, alternating between vertices and triangles. It starts and ends at vertex nodes, uses each triangle node exactly once, and enters and leaves each triangle at distinct vertices. Vertex nodes may recur elsewhere in the trail.

## Depends on

The triangle and vertex incidences of $K$ and trails in its incidence graph (walks with no repeated incidence edge). Each triangle of the simplicial complex has three distinct vertices of $K$.

## Proof depends on

The proof cuts the triangulation along the adjacencies outside a spanning tree of the dual graph. This gives a tree manifold, a triangulated polygon without interior vertices. Lemmas 3 and 4 construct a connected scaffold on it: a subgraph containing all triangle nodes with degree two and with at most two odd-degree vertex nodes. They first construct a scaffold by induction using ears and then connect its components by local incidence changes. An Euler trail in the connected scaffold gives a facet path. When mapped back to $K$, the chosen entrance and exit corners of each triangle remain distinct vertices of its original simplicial facet. Copies of an original vertex at different positions in the trail can map to the same vertex node.

## Sources

- Demaine, Eppstein, Erickson, Hart, and O’Rourke, [*Vertex-Unfoldings of Simplicial Manifolds*](https://jeffe.cs.illinois.edu/pubs/pdf/vunfoldx.pdf), SoCG 2002, pp. 237–243, §2 (facet path) and §3.1–3.2, Lemmas 3–4 and Theorem 5 (simplicial-complex case).
