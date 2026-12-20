# A tree edge is a bridge iff it is the only edge leaving its subtree

Let $G$ be a connected undirected graph with a nonempty finite vertex set, whose edges join
distinct vertices, with no two edges joining the same pair of vertices, and let $T$ be a spanning
tree of $G$, rooted at a vertex $r$. For a vertex $v$, let $T_v$ be the subtree of $T$ rooted at
$v$: $v$ and its descendants, the vertices whose path to $r$ in $T$ passes through $v$; thus
$T_r = T$. Let $uv$ be an edge of $T$ in which $u$ is the parent of $v$. Then $uv$ is a
[bridge](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/bridges-and-bridgeless-graphs/is-bridge-iff-not-reachable.md) of $G$, an edge whose deletion leaves a graph
that is not connected, if and only if $uv$ is the only edge of $G$ with exactly one endpoint in
$T_v$.

If $G$ has a single vertex,
$T$ has no edge and the statement says nothing.

## Depends on

- [An edge is a cut edge iff deleting it separates its ends](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/bridges-and-bridgeless-graphs/is-bridge-iff-not-reachable.md),
  for bridges, here those of a connected graph
- [Spanning tree](../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md),
  for spanning trees

## Proof depends on

- [Is Bridge iff exists edge Cut eq](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/bridges-and-bridgeless-graphs/is-bridge-iff-exists-edge-cut-eq.md),
  for the converse: an edge that is the only edge between the vertex set of $T_v$ and its
  complement is a bridge

## Sources

- J. Erickson, *Algorithms*, 1st paperback edition, 13 June 2019, CC BY 4.0, read in the author's
  PDF at <https://jeffe.cs.illinois.edu/teaching/algorithms/>: Chapter 6, Exercise 5(c), p. 246,
  for the statement, the subtrees $T_v$ and $T_r = T$; Exercise 5, p. 246, for bridges of a
  connected undirected graph; §5.2, pp. 190–192, for graphs, paths, connected graphs, trees and
  spanning trees. The description of $T_v$ by paths to the root is this page's wording of the
  source's subtree rooted at $v$.
