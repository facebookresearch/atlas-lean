# Linear time and space for a fixed host order

This page concerns the overall cost of computing a time-consistent cophylogeny mapping for one fixed order of the host tree's internal nodes. The mapping is computed by the local pattern-detection and collapse procedure followed by its host-switch relocation step, and the page measures the cost in the total size of the two trees.

Let $H$ be a rooted binary host tree with $m$ nodes whose internal nodes carry a fixed total order (a ranking of divergence times), let $P$ be a rooted binary parasite tree with $k$ nodes, and let $\phi$ map the parasite leaves to host leaves. Let $n = k + m$. A cophylogeny mapping $\Phi$ extends $\phi$ to all of $P$ using the events codivergence, duplication, host switch and loss. The mapping is time-consistent if no host switch connects host edges that do not coexist in the same time interval of the order. The time intervals are the intervals between consecutive depths of host nodes, where the depths follow the order. A cherry is a pair of leaves with a common parent.

The local pattern-detection and collapse procedure processes host cherries in the order of the host node ranking (deepest first). At each cherry it detects the parasite pattern the cherry supports among a constant-size set of local patterns, records the corresponding event and collapses the cherry into its parent. A post-processing step then moves each host switch to take-off and landing edges in the same time interval that minimize the number of induced losses.

**Theorem.** Let $n = k + m$. When the local pattern-detection and collapse procedure is followed by the post-processing step, a time-consistent mapping for one fixed host order is computed in $O(n)$ time and space.

## Sources

- B. Drinkwater and M. A. Charleston, "Introducing TreeCollapse: a novel greedy algorithm to solve the cophylogeny reconstruction problem", BMC Bioinformatics 15 (Suppl. 16) (2014) S14, <https://doi.org/10.1186/1471-2105-15-S16-S14>, PMCID PMC4290644. Theorem 2 and Corollary 1.
