# The LOWPT test for a nonroot articulation point

Let $G$ be a finite simple undirected connected graph. Run a
[depth-first search](depth-first-search-of-undirected-graph.md) from a vertex $s$ with
any ordering of the adjacency lists. Write $\mathrm{NUMBER}(a)$ for the discovery number
of a vertex $a$ and use the [LOWPT values](lowpt.md) of this search.

For each vertex $a \ne s$, the vertex $a$ is an [articulation point](articulation-point.md)
of $G$ if and only if it has a child $v$ in the search tree with

$$
\mathrm{LOWPT}(v) \ge \mathrm{NUMBER}(a).
$$

Equality suffices. A leaf has no such child. For the start vertex use the
[root test](root-is-articulation-point-iff-two-tree-arcs.md).

## Depends on

- [Depth-first search of a connected undirected graph](depth-first-search-of-undirected-graph.md)
- [LOWPT of a vertex in a depth-first search](lowpt.md)
- [Articulation point](articulation-point.md)

## Proof depends on

- [Depth-first search of a connected graph generates a palm tree](dfs-generates-a-palm-tree.md),
  for the parent of $a$ when $a \ne s$
- [In depth-first search, proper ancestors are numbered first](ancestors-are-numbered-first.md),
  to place that parent outside the subtree of $v$
- [Articulation points from LOWPT values](articulation-point-lowpt-criterion.md),
  with the parent of $a$ as the witness $w$ in part 1 and the child $v$ from part 2
  for the converse

## Expansion

The open step is to supply a source or a Lean proof that
[Articulation points from LOWPT values](articulation-point-lowpt-criterion.md)
implies the equivalence above for every nonroot vertex. In particular, the sufficiency
direction needs the parent of $a$ to serve as the witness outside the subtree of $v$.

## Sources

See the [notes on the two LOWPT tests](README.md#the-two-lowpt-tests) and the
[references for this topic](README.md#sources).
