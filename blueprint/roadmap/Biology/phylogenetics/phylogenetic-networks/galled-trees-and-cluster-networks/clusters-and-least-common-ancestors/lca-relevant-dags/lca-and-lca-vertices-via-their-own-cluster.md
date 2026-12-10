# LCA and lca vertices via their own cluster

This page asks when a vertex of a directed acyclic graph is a least common ancestor, or the unique least common ancestor, of some set of leaves. It also asks how large a set of leaves must be to witness this.

**Setting.** Let $G$ be a directed acyclic graph whose set of leaves (out-degree-$0$ vertices) is $X$. Write $u\preceq_G v$ if $v$ is an ancestor of $u$ (there is a directed path from $v$ to $u$, possibly of length $0$), and $C_G(v)=\{x\in X: x\preceq_G v\}$ for the cluster of $v$. For nonempty $A\subseteq X$, a common ancestor of $A$ is a vertex that is an ancestor of every element of $A$. $\mathrm{LCA}_G(A)$ is the set of $\preceq_G$-minimal common ancestors of $A$; if it has exactly one element, that element is $\mathrm{lca}_G(A)$.

**Definitions.**

- $v$ is an *LCA vertex* if $v\in\mathrm{LCA}_G(A)$ for some $A\subseteq X$, and an *lca vertex* if $v=\mathrm{lca}_G(A)$ for some $A$. Such a set $A$ is a *witnessing set* for $v$.
- $|C_G(v)|$ is the number of leaves in $C_G(v)$.

**Lemma.** A vertex $v$ is an LCA (resp. lca) vertex if and only if $v\in\mathrm{LCA}_G(C_G(v))$ (resp. $v=\mathrm{lca}_G(C_G(v))$), and the witnessing set can be taken of size at most $|C_G(v)|$.

## Expansion

If $v\in\mathrm{LCA}_G(A)$ then $A\subseteq C_G(v)$ and every common ancestor of $C_G(v)$ is a common ancestor of $A$, so minimality for $A$ transfers to $C_G(v)$, giving the lemma.

## Sources

- Anna Lindeberg and Marc Hellmuth, "Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints", Bulletin of Mathematical Biology 87 (2025), 44, <https://doi.org/10.1007/s11538-025-01419-z>; numbering as in arXiv:2411.00708: Corollary 3.6.
