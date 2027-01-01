# Canonical pruning of a DAG under (PCC) or (CL)

**Setting.** $G=(V,E)$ is a DAG with leaf set $X$; clusters, the ancestor order, $\mathrm{LCA}_G(A)$ and $\mathrm{lca}_G(A)$ are as in the [characterization of lca-relevant DAGs](characterization-of-lca-relevant-dags-by-clusters.md). Besides (PCC) and strong (CL) from the linked page, $G$ has the *cluster-lca property* (CL) if $\mathrm{lca}_G(C_G(v))$ is well-defined (a unique $\preceq_G$-minimal common ancestor exists) for every $v\in V$; strong (CL) implies (CL). The operator $\ominus$ is that of the page [Pruning non-lca vertices](pruning-non-lca-vertices-and-complexity-of-k-lca-recognition.md).

**Statement.** *(Canonical result under (PCC).)* If $G$ satisfies (PCC) or (CL) and $W$ is the set of vertices that are not lca vertices for any $k$, then $W$ is also the set of non-LCA vertices, it is the unique smallest set whose removal gives an lca-relevant DAG with the preservation properties of [the statement on pruning](pruning-non-lca-vertices-and-complexity-of-k-lca-recognition.md), $\mathfrak{C}_{G\ominus W}=\mathfrak{C}_G$, and removing the shortcuts of $G\ominus W$ gives the Hasse diagram of $\mathfrak{C}_G$. If $\mathfrak{C}_G$ is a hierarchy, the result is the unique phylogenetic tree with that cluster set.

## Depends on

- [Characterization of lca-relevant DAGs by clusters](characterization-of-lca-relevant-dags-by-clusters.md)
- [Pruning non-lca vertices](pruning-non-lca-vertices-and-complexity-of-k-lca-recognition.md), for the operator $\ominus$ and the preservation properties

## Proof depends on

- [Characterization of lca-relevant DAGs by clusters](characterization-of-lca-relevant-dags-by-clusters.md), for (PCC), strong (CL) and the Hasse diagram
- [Pruning non-lca vertices](pruning-non-lca-vertices-and-complexity-of-k-lca-recognition.md), for the safety of the removal

## Expansion

Under (PCC) every surviving vertex is lca of its own cluster and clusters are distinct, so the result is the Hasse diagram up to shortcuts.

## Sources

- Anna Lindeberg and Marc Hellmuth, ["Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints"](README.md#sources).
