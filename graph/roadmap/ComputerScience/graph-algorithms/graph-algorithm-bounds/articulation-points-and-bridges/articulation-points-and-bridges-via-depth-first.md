# Articulation points and bridges via depth-first search

Let $G$ be a finite connected simple graph, that is, a connected undirected graph with finitely many vertices whose edges join distinct vertices, and run depth-first search from one start vertex, assigning discovery times $\mathrm{disc}(u)$ and low values $\mathrm{low}(u)$, the least discovery time reachable from the subtree of $u$ using at most one back edge. A non-root vertex $u$ is an articulation point if and only if it has a child $v$ in the DFS tree with $\mathrm{low}(v) \ge \mathrm{disc}(u)$; the root is an articulation point if and only if it has at least two children. A tree edge $(u, v)$ is a bridge if and only if $\mathrm{low}(v) > \mathrm{disc}(u)$, and no back edge is a bridge. All articulation points, bridges and biconnected components are computed in $O(|V| + |E|)$ time.

## Depends on

- [Result of the depth-first search from a start vertex](depth-first-search-of-undirected-graph.md),
  for the search
- [The procedure DFS and left-first depth-first search](dfs-procedure-and-left-first-search.md),
  for its discovery order $\mathrm{NUMBER}$
- [Directed graph of a state of the search](directed-graph-of-a-search-state.md), for its tree arcs
  and fronds
- [Adjacency structure of a simple graph](adjacency-structure-of-a-simple-graph.md), for the
  adjacency structure of $G$ that the search runs through
- [LOWPT of a vertex in a depth-first search](lowpt.md), for the low values
- [Articulation point](articulation-point.md)
- [An edge is a cut edge iff deleting it separates its ends](../../../../GraphTheory/paths-cycles-connectivity/bridges-and-bridgeless-graphs/is-bridge-iff-not-reachable.md),
  for bridges

## Proof depends on

- [Left-first depth-first search](../../traversal-and-connectivity/depth-first-search/dfs.md)
- [Articulation points from LOWPT values](articulation-point-lowpt-criterion.md)
- [Recurrence for LOWPT](lowpt-recurrence.md)
- [Depth-first search of an undirected graph takes linear time](dfs-of-undirected-graph-linear-time.md)
- [The biconnectivity algorithm runs in linear time and space](biconnectivity-algorithm-linear-time.md)

## Expansion

This node is still to be broken down. The pages of its folder follow Tarjan (1972); a good
expansion also states and links:

- the root and non-root tests for articulation points, from a source that states them.
  [Articulation points from LOWPT values](articulation-point-lowpt-criterion.md) is Tarjan's
  Lemma 5, which does not separate the root from the other vertices. Its proof prints one direction
  of each test: [a root that is an articulation point has at least two tree arcs](root-articulation-point-has-two-tree-arcs.md),
  and a non-root articulation point $a$ has a son $v$ with $\mathrm{LOWPT}(v) \ge a$. The other
  directions are instances of its first part that the paper does not write. Leads, not opened for
  this expansion: the end-of-chapter problem on articulation points, bridges and biconnected
  components in the chapter on elementary graph algorithms of Cormen, Leiserson, Rivest and Stein
  (4th ed.), and §5.3 of Aho, Hopcroft and Ullman, *The Design and Analysis of Computer Algorithms*
  (1974);
- the bridge test, from a source that states it. Leads, not opened: the same problem of Cormen,
  Leiserson, Rivest and Stein, and R. E. Tarjan, "A note on finding the bridges of a graph",
  *Information Processing Letters* 2(6) (1974), 160–161;
- the biconnected components, which Tarjan defines as the subgraphs spanned by the classes of edges
  that lie on a common cycle (Lemma 3, p. 150). Lemma 3 needs a settling source for the definition
  of biconnected components. With such a source, his Corollary 6 (p. 151) and the correctness of the
  [biconnectivity algorithm](biconnectivity-algorithm.md) (Theorem 8, p. 154) can be stated, and
  with [its linear bound](biconnectivity-algorithm-linear-time.md) they give the components in
  linear time;
- the linear-time computation of the articulation points and the bridges. For the articulation
  points the paper says that they "may be determined, all during one search" (p. 151), on the basis
  of Lemma 5 and the recurrence, but states no theorem.

## Sources

- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 4th ed., MIT Press, 2022
- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing* 1(2):146–160, 1972
