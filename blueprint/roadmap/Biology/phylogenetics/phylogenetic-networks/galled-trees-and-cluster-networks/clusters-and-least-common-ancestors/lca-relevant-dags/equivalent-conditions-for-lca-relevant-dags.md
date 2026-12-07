# Equivalent conditions for lca-relevant DAGs

This page collects equivalent conditions for a directed acyclic graph to have every vertex be the unique least common ancestor of some set of leaves. The conditions use the strong (CL) property, path-cluster comparability and the clusters of the vertices.

**Setting.** Let $G$ be a directed acyclic graph whose set of leaves (out-degree-$0$ vertices) is $X$. Write $u\preceq_G v$ if $v$ is an ancestor of $u$ (there is a directed path from $v$ to $u$, possibly of length $0$), and $C_G(v)=\{x\in X: x\preceq_G v\}$ for the cluster of $v$. Two vertices $u,v$ are $\preceq_G$-comparable if $u\preceq_G v$ or $v\preceq_G u$. For nonempty $A\subseteq X$, a common ancestor of $A$ is a vertex that is an ancestor of every element of $A$. $\mathrm{LCA}_G(A)$ is the set of $\preceq_G$-minimal common ancestors of $A$; if it has exactly one element, that element is $\mathrm{lca}_G(A)$.

**Definitions.**

- $v$ is an *LCA vertex* if $v\in\mathrm{LCA}_G(A)$ for some $A\subseteq X$, and an *lca vertex* if $v=\mathrm{lca}_G(A)$ for some $A$. $G$ is *LCA-relevant* (resp. *lca-relevant*) if all its vertices are LCA (resp. lca) vertices.
- $G$ has *(PCC)* if $u,v$ are $\preceq_G$-comparable exactly when $C_G(u)\subseteq C_G(v)$ or $C_G(v)\subseteq C_G(u)$; it has *strong (CL)* if $v=\mathrm{lca}_G(C_G(v))$ for all $v$.

**Theorem.** The following are equivalent: (a) $G$ is lca-relevant; (b) $G$ has strong (CL); (c) $G$ satisfies (PCC) and is LCA-relevant; (d) $G$ satisfies (PCC) and distinct vertices have distinct clusters; (e) $C_G(u)\subseteq C_G(v)\iff u\preceq_G v$ for all $u,v$.

## Expansion

The theorem follows by combining the characterization of LCA and lca vertices by their own cluster and the characterization of LCA-relevance by the clusters of adjacent vertices with the fact that (PCC) turns comparability of clusters into ancestry.

## Sources

- Anna Lindeberg and Marc Hellmuth, "Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints", Bulletin of Mathematical Biology 87 (2025), 44, <https://doi.org/10.1007/s11538-025-01419-z>; numbering as in arXiv:2411.00708: Theorem 4.5.
