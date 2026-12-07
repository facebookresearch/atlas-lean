# Regularization is Hasse(C(G)) iff G satisfies CL

This page asks when the full regularization of a DAG reproduces the Hasse diagram of the complete cluster system of the DAG. It gives a condition on the least common ancestors of clusters that decides this.

**Setting.** A DAG $G$ on $X$ has leaf set $X$; write $v \preceq_G w$ if there is a directed path from $w$ to $v$ in $G$. The *cluster* of a vertex $v$ is $C_G(v) = \{x \in X : x \preceq_G v\}$, and $\mathfrak C(G)$ is the set of clusters. A vertex $v$ is a common ancestor of a non-empty $A \subseteq X$ if $A \subseteq C_G(v)$. It is a least common ancestor (LCA) of $A$ if it is a $\preceq_G$-minimal common ancestor of $A$. $\mathrm{lca}_G(A)$ is *well-defined* if $A$ has exactly one LCA, and then it denotes that vertex. $v$ is a *$k$-lca vertex* if $v = \mathrm{lca}_G(A)$ for some $|A| = k$. An arc $(u,w)$ is a *shortcut* if another directed $u$–$w$ path exists, and $G^-$ deletes all shortcuts. The operator $G \ominus v$ deletes $v$ and joins every parent of $v$ to every child of $v$. For a vertex set $W$, $G \ominus W$ applies this to the vertices of $W$ one after another, and the order does not matter. The *regularization* is $\mathrm{reg}(G) = (G \ominus W)^-$, where $W$ is the set of vertices that are not $k$-lca vertices for any $k \le |X|$. The *Hasse diagram* $\mathrm{Hasse}(\mathfrak C)$ of a set system $\mathfrak C$ on $X$ is the DAG with vertex set $\mathfrak C$ and an arc $A \to B$ whenever $B \subsetneq A$ and no $C \in \mathfrak C$ satisfies $B \subsetneq C \subsetneq A$. $\simeq$ denotes isomorphism of DAGs.

**Theorem.** For every DAG $G$ on $X$, $\mathrm{reg}(G) \simeq \mathrm{Hasse}(\mathfrak C(G))$ if and only if $G$ has the cluster-lca property: $\mathrm{lca}_G(C_G(v))$ is well-defined for every $v$.

## Expansion

The cluster-lca property says no cluster is lost in the regularization, so the regularization reproduces the full cluster system exactly when it holds.

## Sources

- Marc Hellmuth, Anna Lindeberg and Vincent Moulton, "Regularizing and Normalizing DAGs and Phylogenetic Networks", *Bulletin of Mathematical Biology* 88(11) (2026), 209, Theorem 3.8 (second part), <https://doi.org/10.1007/s11538-026-01783-4> (preprint arXiv:2605.21725).
