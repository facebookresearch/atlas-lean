# Attaching a set of leaves to a set of trees

For finite sets $\mathcal P$ and $\mathcal P'$
of rooted phylogenetic trees, each tree given by its family of clusters (the sets of leaves below
its vertices), and a finite set $Z$: $\mathcal P'$ is obtained from $\mathcal P$ by attaching $Z$
when $\mathcal P' = \{T_Z : T \in \mathcal P\}$ for trees $T_Z$ obtained from the trees
$T \in \mathcal P$ by attaching the elements of $Z$ in turn, each as a new leaf of the tree obtained
so far, where a new leaf $z$ is attached to a tree by choosing a cluster $A$ and adding $z$ to the
clusters strictly containing $A$, together with the new clusters $A \cup \{z\}$ and $\{z\}$, or,
when $|A| \ge 2$, adding $z$ to the clusters containing $A$, together with the new cluster $\{z\}$.

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (§2)](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified), where attaching $Z$ to a set of trees attaches $Z$ to each tree, and where a new leaf $z$ is attached to a tree in one of three ways: placing a new vertex inside an edge and hanging $z$ from it, putting a new root above the old one with the old root and $z$ as its children, or hanging $z$ from an interior vertex.
