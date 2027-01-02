# Admissible coincidence graphs

Fix an integer $q \ge 1$. Take $2q$ cyclically indexed edge occurrences, joining in this order the vertices labelled
$i_1, j_1, i_2, j_2, \dots, i_q, j_q$ and back to $i_1$; for $q = 1$ they are two parallel edges between $i_1$ and
$j_1$, a digon. An *identification pattern* identifies some of the vertices labelled $i$ with one another and some of
the vertices labelled $j$ with one another. Its *coincidence graph* is the connected bipartite multigraph that
results: all $2q$ edge occurrences are kept, and edges that get the same two ends stay parallel, two of them forming a
cycle of size $2$. The graph is *admissible* if the cycles it forms are joined to one another by at most one common
vertex and each edge belongs to a unique cycle. In an admissible graph the blocks are the cycles, and the block–cut
tree, with one node for each cycle and one for each vertex shared by several cycles, shows how they are joined: the
graph is a cactus graph, or tree of cycles.

$\mathcal{A}(q, I_i, I_j, b)$ denotes the number of identification patterns whose coincidence graph is admissible,
with $I_i$ identifications of $i$-vertices, $I_j$ identifications of $j$-vertices and exactly $b$ cycles of size $2$.
Here $I_i$ identifications leave $q - I_i$ distinct $i$-vertices, and $I_j$ leave $q - I_j$ distinct $j$-vertices, so
the graph has $I_i + I_j + 1$ cycles.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Benigni and S. Péché, "Eigenvalue distribution of some nonlinear models of random matrices", *Electronic Journal of Probability* 26 (2021), Paper no. 150, 1–37, <https://doi.org/10.1214/21-EJP699>; read in arXiv:1904.03090v3 (13 July 2020), which arXiv links to the journal version; numbering and pages of v3: Definition 3.1, Remark 3.3 and Definition 3.4 (pp. 7–8).
