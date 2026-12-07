# Regular DAGs as shortcut-free lca-relevant DAGs

This page characterizes regular directed acyclic graphs, which are the graphs determined by their set of clusters. The characterization uses shortcuts and least common ancestors.

**Setting.** Let $G$ be a directed acyclic graph whose set of leaves (out-degree-$0$ vertices) is $X$. Write $u\preceq_G v$ if $v$ is an ancestor of $u$ (there is a directed path from $v$ to $u$, possibly of length $0$), and $C_G(v)=\{x\in X: x\preceq_G v\}$ for the cluster of $v$. The cluster set of $G$ is $\mathfrak{C}_G=\{C_G(v): v \text{ a vertex of } G\}$. For nonempty $A\subseteq X$, a common ancestor of $A$ is a vertex that is an ancestor of every element of $A$. $\mathrm{LCA}_G(A)$ is the set of $\preceq_G$-minimal common ancestors of $A$; if it has exactly one element, that element is $\mathrm{lca}_G(A)$.

**Definitions.**

- $v$ is an *lca vertex* if $v=\mathrm{lca}_G(A)$ for some $A\subseteq X$. $G$ is *lca-relevant* if all its vertices are lca vertices.
- For a set system $\mathfrak{C}$ on $X$, its Hasse diagram is the DAG with vertex set $\mathfrak{C}$ and an arc from $A$ to $B$ whenever $B\subsetneq A$ and no $C\in\mathfrak{C}$ satisfies $B\subsetneq C\subsetneq A$. Its vertices $\{x\}$ are relabeled as the leaves $x$.
- $G$ is *regular* if $v\mapsto C_G(v)$ is an isomorphism onto the Hasse diagram of its cluster set $\mathfrak{C}_G$.
- An arc $(a,b)$ of $G$ is a *shortcut* if $G$ has a directed path from $a$ to $b$ that does not use $(a,b)$. $G$ is *shortcut-free* if it has no shortcut.

**Theorem.** $G$ is regular if and only if it is shortcut-free and lca-relevant.

## Sources

- Anna Lindeberg and Marc Hellmuth, "Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints", Bulletin of Mathematical Biology 87 (2025), 44, <https://doi.org/10.1007/s11538-025-01419-z>; numbering as in arXiv:2411.00708: Theorem 4.10.
