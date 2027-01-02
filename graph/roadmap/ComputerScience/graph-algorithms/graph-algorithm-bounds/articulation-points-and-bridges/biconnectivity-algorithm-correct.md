# Tarjan's biconnectivity algorithm returns the edge classes

Let $G=(V,E)$ be a finite simple undirected graph with any ordering of the vertices and
their adjacency lists. Run [Tarjan's biconnectivity algorithm](biconnectivity-algorithm.md),
regarding each edge on the stack as an undirected edge. Its output list contains each
[biconnected component](biconnected-edge-classes.md) of $G$ exactly once and no other sets.
In particular, the set popped through a tree edge $\{a,v\}$ when a call at $v$ returns
to $a$ and starts a component is $B(\{a,v\})$.

The outer loop starts a search in each connected component. An isolated vertex contributes
no edge set, and if $E$ is empty the output list is empty.

## Depends on

- [Tarjan's biconnectivity algorithm](biconnectivity-algorithm.md), for the stack and the rule
  that starts a component when a child returns
- [Biconnected components as classes of edges](biconnected-edge-classes.md), for $B(e)$

## Proof depends on

- [Left-first depth-first search](../../traversal-and-connectivity/depth-first-search/dfs.md),
  for the order of calls
- [Depth-first search discovers only reachable vertices](../../traversal-and-connectivity/depth-first-search/preorder-sound.md)
  and [discovers every reachable vertex](../../traversal-and-connectivity/depth-first-search/preorder-complete.md),
  to restrict each outer call to one connected component
- [Depth-first search directs each edge in one and only one direction](dfs-directs-each-edge-once.md),
  for the unique push of each edge
- [Depth-first search of a connected graph generates a palm tree](dfs-generates-a-palm-tree.md),
  for the tree path closed by each frond
- [Vertices numbered during a depth-first call are descendants of its vertex](dfs-call-numbers-only-descendants.md)
  and [proper ancestors are numbered first](ancestors-are-numbered-first.md),
  for the stack segment belonging to a child
- [Recurrence for LOWPT](lowpt-recurrence.md), for the value at return from a call
- [Articulation points from LOWPT values](articulation-point-lowpt-criterion.md),
  for separation at the parent of a completed subtree
- [The biconnected components partition the edges](biconnected-edge-partition.md),
  for identifying components by their edges

## Sources

See [the edge and vertex conventions](README.md#edge-and-vertex-conventions) and the
[references for this topic](README.md#sources). The procedure and its
[time bound](biconnectivity-algorithm-linear-time.md) have separate statements.
