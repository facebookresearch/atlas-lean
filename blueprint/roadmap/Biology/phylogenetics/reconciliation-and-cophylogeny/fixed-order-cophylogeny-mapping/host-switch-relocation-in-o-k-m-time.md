# Host-switch relocation in O(k + m) time

This page concerns a post-processing step for cophylogeny mappings computed for a fixed order of the host tree's internal nodes. The step moves each host switch to cut down the number of losses, and the page asks how much time it takes.

Let $H$ be a rooted binary host tree with $m$ nodes whose internal nodes carry a fixed total order (a ranking of divergence times), and let $P$ be a rooted binary parasite tree with $k$ nodes. A cophylogeny mapping $\Phi$ extends the map of parasite leaves to host leaves to all of $P$ using the events codivergence, duplication, host switch and loss. Each node $v$ of $H$ has a depth $d(v)$, its distance from the root. The root has depth $0$, the internal nodes have distinct integer depths that follow the order, and all leaves share one larger depth. The time intervals of the order are the intervals between consecutive depths, and a host edge from $u$ to its child $v$ lies in each time interval between $d(u)$ and $d(v)$.

In a host switch at a parasite node $p$ with children mapped to host nodes $s$ and $t$, the parasite takes off from one host edge $e_i$ (the take-off edge) and lands on another host edge $e_j$ (the landing edge). The losses the switch induces are the loss events between $e_i$ and $s$ and between $e_j$ and $t$. An optimal location for the switch is a pair $e_i, e_j$ of edges of $H$ in the same time interval for which this number of losses is minimal. After a preprocessing of $H$, a level-ancestor query returns, for a host node $v$ and a depth, the ancestor of $v$ at that depth in constant time.

The post-processing step runs bottom up through $\Phi$. At each host switch it moves the take-off and landing edges to an optimal location and keeps the order of the codivergence, duplication and host switch events.

**Lemma.** Let $\Phi$ be a mapping reported by the local pattern-detection and collapse procedure. Then a post-processing step that relocates each host switch to take-off and landing edges in the same time interval minimizing the number of induced losses (using constant-time level-ancestor queries) also runs in $O(k + m)$ time.

## Sources

- B. Drinkwater and M. A. Charleston, "Introducing TreeCollapse: a novel greedy algorithm to solve the cophylogeny reconstruction problem", BMC Bioinformatics 15 (Suppl. 16) (2014) S14, <https://doi.org/10.1186/1471-2105-15-S16-S14>, PMCID PMC4290644. Lemma 4.
