# Recognizing DAGs that are lca-relevant for given sizes is NP-complete

**Setting.** $G=(V,E)$ is a DAG with leaf set $X$; clusters, the ancestor order, $\mathrm{LCA}_G(A)$ and $\mathrm{lca}_G(A)$ are as in the [characterization of lca-relevant DAGs](characterization-of-lca-relevant-dags-by-clusters.md). The $\mathscr{I}$-lca-relevant and $\mathscr{I}$-LCA-relevant DAGs, for a set $\mathscr{I}\subseteq\{1,\dots,|X|\}$ of sizes with $1\in\mathscr{I}$, are defined on the page [Pruning non-lca vertices](pruning-non-lca-vertices-and-complexity-of-k-lca-recognition.md).

**Statement.** Deciding whether $G$ is $\mathscr{I}$-LCA-relevant or $\mathscr{I}$-lca-relevant for a given $\mathscr{I}$ is NP-complete.

The set $\mathscr{I}$ is a part of the input.

## Depends on

- [Characterization of lca-relevant DAGs by clusters](characterization-of-lca-relevant-dags-by-clusters.md)
- [Pruning non-lca vertices](pruning-non-lca-vertices-and-complexity-of-k-lca-recognition.md), for the notions with prescribed sizes

## Sources

- Anna Lindeberg and Marc Hellmuth, ["Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints"](README.md#sources).
