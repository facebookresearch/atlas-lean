# Simple edge unfolding after affine stretching

Let $P$ be the boundary of a full-dimensional compact convex polyhedron in $\mathbb{R}^3$. Let $u$ be a unit vector such that the height $h(x)=\langle x,u\rangle$ attains its maximum and minimum at unique vertices of $P$. Let $T$ be a spanning tree of the edge graph of $P$ such that $h$ strictly decreases along each path in $T$ from a leaf to the height-minimizing vertex. For $\lambda>0$ define the normalized stretch by

$$
A_\lambda(x)=\langle x,u\rangle u+\lambda^{-1}\bigl(x-\langle x,u\rangle u\bigr).
$$

For this $u$ and $T$, for all sufficiently large $\lambda$ the planar development of $A_\lambda(P)$ cut along $A_\lambda(T)$ is simple: the development of the cut surface is injective. The cuts are edges of the transformed polyhedron. This is the edge-tree case of Ghomi's Theorem 1.1.

For a direction satisfying the height hypothesis, each vertex except the minimum has a lower adjacent vertex. Choose one descending edge from each nonminimal vertex; strict decrease and finiteness give paths to the minimum, and these edges form a spanning tree. Consequently a sufficiently stretched affine image of the given polyhedron admits a simple edge unfolding (Corollary 1.2 and Note 1.6). The claim concerns a chosen monotone tree after stretching, not all spanning trees or the unchanged geometry.

## Depends on

- [Convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): use its three-dimensional boundary.
- [Face of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-face.md): the zero- and one-dimensional faces supply vertices and edges.
- [Spanning tree](../../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md): the choice of $T$ in the edge graph.

The edge graph has these vertices and connects the endpoints of each edge. The statement needs simple paths in a spanning tree, the Euclidean height and affine map above, and an intrinsic cut surface and planar development. Cutting separates the two sides of each cut edge and distinguishes the resulting boundary incidences at vertices; the planar development preserves the local face geometry.

## Proof depends on

For the tree existence argument, use convexity to give each nonminimal vertex a descending edge (Note 1.6). For simplicity, Ghomi constructs the cut surface and its boundary development (§4), uses a criterion for simplicity of the closed curve bounding a planar immersed disk (§5), and controls mixed developments of monotone subtrees under stretching (§§6–8).

## Sources

- Mohammad Ghomi, [*Affine unfoldings of convex polyhedra*](https://msp.org/gt/2014/18-5/gt-v18-n5-p09-p.pdf), *Geometry & Topology* **18** (2014), 3055–3090, DOI `10.2140/gt.2014.18.3055`; §1, Theorem 1.1 and Corollary 1.2, pp. 3055–3056; Notes 1.5–1.6, p. 3058.
