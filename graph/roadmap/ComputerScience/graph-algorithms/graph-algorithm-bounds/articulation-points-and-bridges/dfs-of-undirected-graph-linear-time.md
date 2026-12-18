# Depth-first search of an undirected graph takes linear time

Let $G$ be a connected undirected graph with $|V|$ vertices, finitely many, and $|E|$ edges, whose
edges join distinct vertices. The [depth-first search](depth-first-search-of-undirected-graph.md)
of $G$, from any start vertex and with any adjacency structure, terminates, examines each edge of
$G$ exactly twice, and on a random-access machine takes time $O(|V|, |E|)$: there are constants
$k_0$, $k_1$ and $k_2$, independent of $G$, such that it takes at most
$k_0 + k_1 |V| + k_2 |E|$ steps.

## Depends on

- [Result of the depth-first search from a start vertex](depth-first-search-of-undirected-graph.md)
- [Adjacency structure of a simple graph](adjacency-structure-of-a-simple-graph.md), for the
  adjacency structure of $G$ that the search runs through

## Proof depends on

- [The procedure DFS and left-first depth-first search](dfs-procedure-and-left-first-search.md),
  for the search having a result, numbering the vertices in the order in which the left-first
  search discovers them and building its tree arcs as that search records parents
- [Result of the depth-first search from a start vertex](depth-first-search-of-undirected-graph.md),
  for counting the work of the recursive search itself: a call is made only on an unnumbered
  vertex and numbers it at once, so no vertex has two calls, and each call scans its adjacency
  list once, one scan step per entry; with every vertex numbered, there is one call per vertex
  and every adjacency list is scanned exactly once
- [Adjacency structure of a simple graph](adjacency-structure-of-a-simple-graph.md), for each edge
  giving exactly two list entries, one in the adjacency list of each of its ends

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: the notation $O(f_1, \dots, f_n)$ and the random-access model, p. 147; §2, proof
  of Theorem 1, p. 148 ("each edge in the graph is examined exactly twice. Therefore the time
  required by the search is linear in V and E").
