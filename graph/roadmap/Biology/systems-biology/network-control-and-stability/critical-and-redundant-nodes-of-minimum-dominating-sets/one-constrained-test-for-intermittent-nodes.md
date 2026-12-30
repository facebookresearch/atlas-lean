# One constrained test for intermittent nodes

Let $G$ be a finite simple undirected graph and let $M$ be a [minimum dominating set](minimum-dominating-set.md) (MDS) of $G$. Let $I$ be a set of nodes known to be [critical](critical-nodes.md) and $O$ a set of nodes known to be [redundant](redundant-nodes.md), for example by the rules for [two leaf neighbours](two-leaf-neighbours-make-a-node-critical.md) and for [critical neighbours](all-critical-neighbours-make-a-node-redundant.md). Either set may be empty.

**Theorem.** A node $v$ of $G$ is [intermittent](intermittent-nodes.md) if and only if $G$ has a [dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md) $T$ with $|T| \le |M|$, $I \subseteq T$ and $O \cap T = \emptyset$ such that $v \in T$ exactly when $v \notin M$.

So one feasibility problem decides the class of $v$ once $M$ is known. If there is no such $T$, then $v$ is critical when $v \in M$ and redundant when $v \notin M$.

## Remarks

The source's claims beyond the statement above. In a pre-processing step, the rule for two leaf neighbours is applied to every node, then the rule for critical neighbours to every remaining node. The nodes so labeled are fixed in (critical) or out of (redundant) the integer linear program (ILP) for the MDS, and only the remaining nodes need the exact per-node test: solve the MDS ILP once, then for each MDS node not yet labeled decide criticality, and for each non-MDS node not yet labeled decide redundancy, each by a further ILP with the node forced out or in. In scale-free graphs, where many nodes have degree $1$ and hubs tend to be critical, this removes most ILP solves and constraints. On synthetic scale-free networks with degree exponent $\gamma = 2$ and mean degree $2$ the resulting exact procedure ran about 180 times faster than the previous all-ILP method and handled up to $10{,}000$ nodes; with $\gamma = 2.5$ and mean degree $3$ it reached $25{,}000$ nodes. Applied to protein interaction networks of eight organisms, the critical set is small (under about $10\%$ of proteins), enriched in high-degree proteins and significantly enriched in essential genes (two-sided Fisher exact test, $P<0.05$ in all organisms except fission yeast).

## Sources

- M. Ishitsuka, T. Akutsu, J. C. Nacher, "Critical controllability in proteome-wide protein interaction network integrating transcriptome", Scientific Reports 6 (2016) 23541, Methods: Proposition 2.2 (critical proposition, quoted from earlier work of Nacher and Akutsu), Proposition 1 (redundant proposition) and the algorithm description; Results: Figure 2 and Table 1, <https://doi.org/10.1038/srep23541>, PMCID PMC4819195.
- The equivalence is derived here from the test in the algorithm description of this source.
