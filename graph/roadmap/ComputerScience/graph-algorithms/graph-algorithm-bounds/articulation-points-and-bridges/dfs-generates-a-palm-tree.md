# Depth-first search of a connected graph generates a palm tree

Let $G$ be a connected undirected graph with finitely many vertices, whose edges join distinct
vertices, and let $P$ be the directed graph that a
[depth-first search](depth-first-search-of-undirected-graph.md) of $G$ generates, from any start vertex and
with any adjacency structure. Then $P$ is a [palm tree](palm-tree.md) whose tree arcs are the arcs
$v \to w$ constructed by the search and whose fronds are the arcs $v \dashrightarrow w$ it
constructs.

## Depends on

- [Depth-first search of a connected undirected graph](depth-first-search-of-undirected-graph.md)
- [Palm tree](palm-tree.md)

## Proof depends on

- [Depth-first search discovers each vertex at most once](../../traversal-and-connectivity/depth-first-search/preorder-nodup.md),
  for no vertex receiving a second number
- [Depth-first search discovers every reachable vertex](../../traversal-and-connectivity/depth-first-search/preorder-complete.md),
  for every vertex receiving a number in the course of the search
- [A DFS forest root has no parent](../../traversal-and-connectivity/depth-first-search/forest-root-has-no-parent.md),
  for the start vertex, the head of no tree arc
- [Every discovered vertex is a forest root or has a unique parent](../../traversal-and-connectivity/depth-first-search/mem-forest-roots-or-exists-unique-parent.md),
  for every other vertex, the head of exactly one tree arc
- [Parent chains in a DFS forest end at a forest root](../../traversal-and-connectivity/depth-first-search/parent-chain-reaches-root.md),
  for the connectedness of the tree arcs
- [Vertices numbered during a depth-first call are descendants of its vertex](dfs-call-numbers-only-descendants.md),
  for the fronds leading to ancestors

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: §2, Theorem 1 (first part) and its proof, pp. 148–150.
