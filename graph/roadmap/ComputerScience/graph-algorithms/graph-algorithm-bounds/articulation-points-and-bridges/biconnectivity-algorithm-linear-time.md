# The biconnectivity algorithm runs in linear time and space

Let $G$ be an undirected graph with $|V|$ vertices, finitely many, and $|E|$ edges, whose edges
join distinct vertices. The [biconnectivity algorithm](biconnectivity-algorithm.md), applied to
$G$ with any adjacency structure, requires space and time $O(|V|, |E|)$ on a random-access
machine: there are constants $k_0$, $k_1$ and $k_2$, independent of $G$, such that its space and
its time are each at most $k_0 + k_1 |V| + k_2 |E|$.

## Depends on

- [Tarjan's biconnectivity algorithm](biconnectivity-algorithm.md)

## Proof depends on

- [Depth-first search of an undirected graph takes linear time](dfs-of-undirected-graph-linear-time.md),
  for "The algorithm is an elaboration of the depth-first search procedure DFS"

## Sources

- R. E. Tarjan, "Depth-first search and linear graph algorithms", *SIAM Journal on Computing*
  1(2) (1972), 146–160, <https://doi.org/10.1137/0201010>; the published article, read in the
  publisher's PDF: the notation $O(f_1, \dots, f_n)$ and the random-access model, p. 147; §3,
  Theorem 7, p. 153, and its proof, p. 154.
