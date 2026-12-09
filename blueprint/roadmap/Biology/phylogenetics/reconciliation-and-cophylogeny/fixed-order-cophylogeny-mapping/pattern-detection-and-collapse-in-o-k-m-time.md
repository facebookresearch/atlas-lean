# Pattern detection and collapse in O(k + m) time

This page concerns the main phase of the local pattern-detection and collapse procedure for a host tree whose internal nodes carry a fixed order. In that phase the procedure detects parasite patterns at each host cherry and collapses the trees. The page asks how much time the phase takes in terms of the sizes of the two trees.

Let $H$ be a rooted binary host tree with $m$ nodes whose internal nodes carry a fixed total order (a ranking of divergence times), let $P$ be a rooted binary parasite tree, and let $\phi$ map the parasite leaves to host leaves. Let $k$ be the number of nodes of $P$; it measures the cost of mapping the parasite tree into the host tree. A cophylogeny mapping $\Phi$ extends $\phi$ to all of $P$ using the events codivergence, duplication, host switch and loss. A cherry is a pair of leaves with a common parent. The current and future cherries of $H$ are its cherries together with the pairs of sibling nodes that become cherries once the cherries below them have been collapsed.

The local pattern-detection and collapse procedure processes host cherries in the order of the host node ranking (deepest first). At each cherry it detects the parasite pattern the cherry supports among a constant-size set of local patterns, records the corresponding event and collapses the cherry into its parent. The set has eight patterns. Four base patterns detect codivergence, duplication, host switch and loss. Four hybrid patterns (codivergence-switch, duplication-switch, loss-switch and double switch) each detect two consecutive events. Each pattern is found by a depth-first search through a constant number of levels of $P$.

A codivergence collapses both a host cherry and a parasite cherry, and a duplication or host switch collapses a parasite cherry. When no pattern is formed with the parasite tree, the procedure infers a loss and collapses the host cherry. The patterns found at a host cherry are stored as a list. If the cherry is collapsed before its list is processed, the list passes to the cherry's parent, so each pattern is detected only once.

**Lemma.** When the procedure processes the current and future host cherries in order, all patterns can be detected and collapsed in $O(k + m)$ time.

## Expansion

Each parasite cherry consumes at least three nodes and reuses one, which bounds the total number of patterns by $O(k)$.

## Sources

- B. Drinkwater and M. A. Charleston, "Introducing TreeCollapse: a novel greedy algorithm to solve the cophylogeny reconstruction problem", BMC Bioinformatics 15 (Suppl. 16) (2014) S14, <https://doi.org/10.1186/1471-2105-15-S16-S14>, PMCID PMC4290644. Lemma 3.
