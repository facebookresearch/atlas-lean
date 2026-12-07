# LCA-relevance via clusters of adjacent vertices

This page characterizes the directed acyclic graphs in which every vertex is a least common ancestor of some set of leaves. The characterization uses the clusters of the two ends of each arc.

**Setting.** Let $G$ be a directed acyclic graph whose set of leaves (out-degree-$0$ vertices) is $X$. Write $u\preceq_G v$ if $v$ is an ancestor of $u$ (there is a directed path from $v$ to $u$, possibly of length $0$), and $C_G(v)=\{x\in X: x\preceq_G v\}$ for the cluster of $v$. For nonempty $A\subseteq X$, a common ancestor of $A$ is a vertex that is an ancestor of every element of $A$, and $\mathrm{LCA}_G(A)$ is the set of $\preceq_G$-minimal common ancestors of $A$. Two vertices are *adjacent* if an arc of $G$ joins them, that is, one is a child of the other.

**Definitions.**

- $v$ is an *LCA vertex* if $v\in\mathrm{LCA}_G(A)$ for some $A\subseteq X$.
- $G$ is *LCA-relevant* if all its vertices are LCA vertices.

**Theorem.** $G$ is LCA-relevant if and only if no two adjacent vertices have the same cluster.

## Expansion

A child $u$ of $v$ with $C_G(u)=C_G(v)$ is a common ancestor of $C_G(v)$ below $v$, which is the only obstruction to $v$ being minimal, giving the theorem.

## Sources

- Anna Lindeberg and Marc Hellmuth, "Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints", Bulletin of Mathematical Biology 87 (2025), 44, <https://doi.org/10.1007/s11538-025-01419-z>; numbering as in arXiv:2411.00708: Theorem 4.4.
