# Time consistency of fixed-order cherry collapse

This page concerns the local pattern-detection and collapse procedure for cophylogeny mapping when the internal nodes of the host tree carry a fixed order. It asks whether the host switches the procedure records can make a reported mapping biologically infeasible.

Let $H$ be a rooted binary host tree with $m$ nodes whose internal nodes carry a fixed total order (a ranking of divergence times), let $P$ be a rooted binary parasite tree, and let $\phi$ map the parasite leaves to host leaves. A cophylogeny mapping $\Phi$ extends $\phi$ to all of $P$ using the events codivergence, duplication, host switch and loss; it is time-consistent if no host switch connects host edges that do not coexist in the same time interval of the order. A cherry is a pair of leaves with a common parent.

The order is realised by depths. Each node $v$ of $H$ has a depth $d(v)$, its distance from the root as a sum of branch lengths. The depths are chosen so that the root has depth $0$, the internal nodes have distinct integer depths that follow the order and increase from parent to child, and all leaves share one depth greater than that of every internal node. The time intervals of the order are the intervals between consecutive depths, and a host edge from a node $u$ to its child $v$ lies in each time interval between $d(u)$ and $d(v)$. In a host switch a parasite divergence leaves one child on the host edge where the parasite sits, the take-off edge, and moves the other child to a different host edge, the landing edge.

The local pattern-detection and collapse procedure processes host cherries in the order of the host node ranking (deepest first, that is, in decreasing depth $d$ of their parents). At each cherry it detects the parasite pattern the cherry supports among a constant-size set of local patterns, records the corresponding event and collapses the cherry into its parent.

**Theorem.** Let the local pattern-detection and collapse procedure run on $(H, P, \phi)$ with the fixed order. Every host switch it records connects edges in the same time interval, so every reported mapping is time-consistent.

## Expansion

Time inconsistency would require a cherry with parent $a_{\mathrm{parent}}$ forming a switch pattern with a host node $b$ that has $d(b) < d(a_{\mathrm{parent}})$, which places $b$ closer to the root than the cherry's parent. Processing cherries in decreasing depth of their parents rules this out, so the proof is by contradiction.

## Sources

- B. Drinkwater and M. A. Charleston, "Introducing TreeCollapse: a novel greedy algorithm to solve the cophylogeny reconstruction problem", BMC Bioinformatics 15 (Suppl. 16) (2014) S14, <https://doi.org/10.1186/1471-2105-15-S16-S14>, PMCID PMC4290644. Theorem 1.
