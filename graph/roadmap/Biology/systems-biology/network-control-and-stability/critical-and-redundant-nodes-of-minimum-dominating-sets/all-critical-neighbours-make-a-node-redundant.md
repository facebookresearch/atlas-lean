# A node with a nonempty neighbourhood consisting entirely of critical nodes is redundant

Let $G$ be a finite simple undirected graph. If a node $v$ of $G$ has at least one neighbour and every neighbour of $v$ is [critical](critical-nodes.md), then $v$ is [redundant](redundant-nodes.md): it belongs to no [minimum dominating set](minimum-dominating-set.md) of $G$.

The condition that $v$ has a neighbour cannot be dropped: a node without neighbours belongs to every dominating set, so it is critical.

## Sources

- M. Ishitsuka, T. Akutsu, J. C. Nacher, "Critical controllability in proteome-wide protein interaction network integrating transcriptome", Scientific Reports 6 (2016) 23541, Methods: Proposition 2.2 (critical proposition, quoted from earlier work of Nacher and Akutsu), Proposition 1 (redundant proposition) and the algorithm description; Results: Figure 2 and Table 1, <https://doi.org/10.1038/srep23541>, PMCID PMC4819195.
