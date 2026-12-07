# Each grounded set system has an lca-relevant DAG

This page asks which set systems arise as the cluster set of a phylogenetic directed acyclic graph in which every vertex is the unique least common ancestor of some set of leaves.

**Setting.** Let $G$ be a directed acyclic graph whose set of leaves (out-degree-$0$ vertices) is $X$. Write $u\preceq_G v$ if $v$ is an ancestor of $u$ (there is a directed path from $v$ to $u$, possibly of length $0$), and $C_G(v)=\{x\in X: x\preceq_G v\}$ for the cluster of $v$. The cluster set of $G$ is $\mathfrak{C}_G=\{C_G(v): v \text{ a vertex of } G\}$. For nonempty $A\subseteq X$, a common ancestor of $A$ is a vertex that is an ancestor of every element of $A$. $\mathrm{LCA}_G(A)$ is the set of $\preceq_G$-minimal common ancestors of $A$; if it has exactly one element, that element is $\mathrm{lca}_G(A)$.

**Definitions.**

- $v$ is an *lca vertex* if $v=\mathrm{lca}_G(A)$ for some $A\subseteq X$. $G$ is *lca-relevant* if all its vertices are lca vertices.
- A set system $\mathfrak{C}$ on $X$ is a set of subsets of $X$. It is *grounded* if it contains all singletons $\{x\}$, $x\in X$, and does not contain $\emptyset$; $X$ itself need not belong to $\mathfrak{C}$.
- $G$ is *phylogenetic* if no vertex has out-degree $1$ and in-degree at most $1$.

**Theorem.** For every grounded set system $\mathfrak{C}$ on $X$, there is a phylogenetic lca-relevant DAG $G$ with $\mathfrak{C}_G=\mathfrak{C}$.

## Sources

- Anna Lindeberg and Marc Hellmuth, "Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints", Bulletin of Mathematical Biology 87 (2025), 44, <https://doi.org/10.1007/s11538-025-01419-z>; numbering as in arXiv:2411.00708: Corollary 4.11.
