# A tree edge is a bridge iff the child's LOWPT exceeds the parent's number

Let $G$ be a finite simple undirected connected graph. Run a
[depth-first search](depth-first-search-of-undirected-graph.md) from any vertex with
any ordering of the adjacency lists. Write $\mathrm{NUMBER}(a)$ for the discovery
number of $a$ and use the [LOWPT values](lowpt.md) of this search.

For a tree arc $a \to v$, the undirected edge $\{a,v\}$ is a
[bridge](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/bridges-and-bridgeless-graphs/is-bridge-iff-not-reachable.md)
if and only if

$$
\mathrm{LOWPT}(v) > \mathrm{NUMBER}(a).
$$

The inequality is strict, including when $a$ is the root. No edge directed as a frond
is a bridge. In a one-vertex graph there are no edges to test.

## Depends on

- [Depth-first search of a connected undirected graph](depth-first-search-of-undirected-graph.md)
- [LOWPT of a vertex in a depth-first search](lowpt.md)
- [An edge is a cut edge iff deleting it separates its ends](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/bridges-and-bridgeless-graphs/is-bridge-iff-not-reachable.md)

## Proof depends on

- [Depth-first search of a connected graph generates a palm tree](dfs-generates-a-palm-tree.md),
  for the spanning tree and the ancestor at the head of each frond
- [Depth-first search directs each edge in one and only one direction](dfs-directs-each-edge-once.md),
  for the split into tree edges and fronds
- [In depth-first search, proper ancestors are numbered first](ancestors-are-numbered-first.md),
  to identify the fronds leaving the subtree of $v$ by their heads' numbers
- [Every bridge of a connected graph is an edge of every spanning tree](every-bridge-is-in-every-spanning-tree.md),
  to exclude fronds
- [A tree edge is a bridge iff it is the only edge leaving its subtree](tree-edge-is-bridge-iff-only-edge-leaving-subtree.md),
  applied to the subtree rooted at $v$

## Sources

See the [notes on the two LOWPT tests](README.md#the-two-lowpt-tests) and the
[references for this topic](README.md#sources).
