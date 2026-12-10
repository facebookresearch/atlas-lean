# Linear-time ordering of host cherries

This page concerns the first step of the local pattern-detection and collapse procedure for a host tree whose internal nodes carry a fixed order. That step builds the list of host cherries, present and future, in the order in which the procedure will process them, and the page asks how much time this takes.

Let $H$ be a rooted binary host tree with $m$ nodes whose internal nodes carry a fixed total order (a ranking of divergence times). A cherry is a pair of leaves with a common parent. The current and future cherries of $H$ are its cherries together with the pairs of sibling nodes that become cherries once the cherries below them have been collapsed into their parents.

The order is realised by depths. Each node $v$ of $H$ has a depth $d(v)$, its distance from the root as a sum of branch lengths. The root has depth $0$, the internal nodes have distinct integer depths that follow the order, and all leaves share one depth greater than that of every internal node. The local pattern-detection and collapse procedure processes host cherries in the order of the host node ranking (deepest first, that is, in decreasing depth $d$ of their parents).

**Lemma.** Given $H$ with its fixed order, the ordered list of current and future cherries can be built in $O(m)$ time.

## Expansion

The cherry list is produced by computing root distances in one traversal and bucket-sorting by depth.

## Sources

- B. Drinkwater and M. A. Charleston, "Introducing TreeCollapse: a novel greedy algorithm to solve the cophylogeny reconstruction problem", BMC Bioinformatics 15 (Suppl. 16) (2014) S14, <https://doi.org/10.1186/1471-2105-15-S16-S14>, PMCID PMC4290644. Lemma 1.
