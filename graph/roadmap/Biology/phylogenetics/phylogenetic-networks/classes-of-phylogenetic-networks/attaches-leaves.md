# Attaching a set of leaves

For rooted phylogenetic trees $T$ and $T'$, each given by its
family of clusters (the sets of leaves below its vertices), and a finite set $Z$: $T'$ is obtained
from $T$ by attaching $Z$ when the elements of $Z$ are attached in turn, in some order, each as a
new leaf of the tree obtained so far, where a new leaf $z$ is attached to a tree by choosing a
cluster $A$ and adding $z$ to the clusters strictly containing $A$, together with the new clusters
$A \cup \{z\}$ and $\{z\}$, or, when $|A| \ge 2$, adding $z$ to the clusters containing $A$,
together with the new cluster $\{z\}$.

## Sources

- [S. Linz and C. Semple, *Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies* (§2)](<https://arxiv.org/abs/1712.04131v2>) (not read; unverified), where attaching $Z$ attaches its elements in turn, each as a new leaf, and where a new leaf $z$ is attached to a tree in one of three ways: placing a new vertex inside an edge and hanging $z$ from it, putting a new root above the old one with the old root and $z$ as its children, or hanging $z$ from an interior vertex.
