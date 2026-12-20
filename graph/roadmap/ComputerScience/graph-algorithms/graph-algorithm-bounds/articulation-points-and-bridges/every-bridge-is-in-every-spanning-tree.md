# Every bridge of a connected graph is an edge of every spanning tree

Let $G$ be a connected undirected graph with a nonempty finite vertex set $V$, whose edges join
distinct vertices, with no two edges joining the same pair of vertices. A bridge of $G$ is an edge
$e$ of $G$ such that the graph $G - e$, obtained from $G$ by deleting $e$ and keeping every vertex,
is not connected: some two vertices are joined by no path in $G - e$. A spanning tree of $G$ is a
subgraph of $G$ that contains every vertex of $G$, is connected and contains no cycle. Then every
bridge of $G$ is an edge of every spanning tree of $G$.

If $G$ has a single vertex, it has no edge, hence no bridge, and its only spanning tree has no
edge.

## Remarks

The source's claims beyond the statement above. The source observes that the statement implies
that $G$ has at most $|V| - 1$ bridges (Erickson, Chapter 6, Exercise 5(b), p. 246).

## Depends on

- [An edge is a cut edge iff deleting it separates its ends](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/bridges-and-bridgeless-graphs/is-bridge-iff-not-reachable.md),
  for bridges, here those of a connected graph
- [Spanning tree](../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/is-spanning-tree.md),
  for spanning trees

## Proof depends on

None.

## Sources

- J. Erickson, *Algorithms*, 1st paperback edition, 13 June 2019, CC BY 4.0, read in the author's
  PDF at <https://jeffe.cs.illinois.edu/teaching/algorithms/>: Chapter 6, Exercise 5, p. 246, for
  a bridge of a connected undirected graph, and Exercise 5(b), p. 246, for the statement; §5.2,
  pp. 190–192, for graphs (a nonempty finite vertex set and a set of edges, each a pair of distinct
  vertices), subgraphs, paths, connected graphs, cycles, trees and spanning trees.
