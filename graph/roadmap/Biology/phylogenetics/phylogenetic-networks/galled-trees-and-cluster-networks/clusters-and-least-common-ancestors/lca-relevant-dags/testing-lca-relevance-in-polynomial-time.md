# Testing lca-relevance in polynomial time

**Setting.** $G=(V,E)$ is a DAG with leaf set $X$; clusters, the ancestor order, $\mathrm{LCA}_G(A)$ and $\mathrm{lca}_G(A)$ are as in the [characterization of lca-relevant DAGs](characterization-of-lca-relevant-dags-by-clusters.md). The $\mathscr{I}$-lca-relevant and $\mathscr{I}$-LCA-relevant DAGs, for a set $\mathscr{I}\subseteq\{1,\dots,|X|\}$ of sizes with $1\in\mathscr{I}$, are defined on the page [Pruning non-lca vertices](pruning-non-lca-vertices-and-complexity-of-k-lca-recognition.md).

**Statement.** *(Tractable case.)* Without the size restriction, membership $v\in\mathrm{LCA}_G(A)$ and $v=\mathrm{lca}_G(A)$ can be tested in $O((|V|+|E|)|A|)$ time, so lca- and LCA-relevance are decidable in polynomial time. If $\mathfrak{C}_G$ has no three pairwise overlapping clusters ([N3O](../clustering-systems-of-level-1-networks/closed-clustering-systems-with-property-l-characterize-level-1-networks.md)), the $\mathscr{I}$-versions are also polynomial.

## Depends on

- [Characterization of lca-relevant DAGs by clusters](characterization-of-lca-relevant-dags-by-clusters.md)
- [Pruning non-lca vertices](pruning-non-lca-vertices-and-complexity-of-k-lca-recognition.md), for the notions with prescribed sizes
- [Closed clustering systems with property (L) characterize level-1 networks](../clustering-systems-of-level-1-networks/closed-clustering-systems-with-property-l-characterize-level-1-networks.md), for the notions of overlap and (N3O) only

## Proof depends on

- [Characterization of lca-relevant DAGs by clusters](characterization-of-lca-relevant-dags-by-clusters.md), statement 1, by which a vertex is an lca or LCA vertex exactly when it is one for its own cluster

## Expansion

Under (N3O) the number of candidate minimal subsets is polynomially bounded, which restores tractability.

## Sources

- Anna Lindeberg and Marc Hellmuth, ["Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints"](README.md#sources).
