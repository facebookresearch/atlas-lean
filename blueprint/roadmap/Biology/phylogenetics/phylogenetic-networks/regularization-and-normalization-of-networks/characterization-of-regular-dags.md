# Characterization of regular DAGs

This page asks which DAGs on a leaf set are regular, that is, which DAGs look exactly like the Hasse diagram of their own clusters. It answers the question in terms of least common ancestors and shortcuts.

**Setting.** A DAG $G$ on $X$ has leaf set $X$; write $v \preceq_G w$ if there is a directed path from $w$ to $v$ in $G$. The *cluster* of a vertex $v$ is $C_G(v) = \{x \in X : x \preceq_G v\}$, and $\mathfrak C(G)$ is the set of clusters. A vertex $v$ is a common ancestor of a non-empty $A \subseteq X$ if $A \subseteq C_G(v)$. It is a least common ancestor (LCA) of $A$ if it is a $\preceq_G$-minimal common ancestor of $A$. $\mathrm{lca}_G(A)$ is *well-defined* if $A$ has exactly one LCA, and then it denotes that vertex. $v$ is a *$k$-lca vertex* if $v = \mathrm{lca}_G(A)$ for some $|A| = k$. $G$ is *lca-relevant* if every vertex is a $k$-lca vertex for some $k \le |X|$. The *Hasse diagram* $\mathrm{Hasse}(\mathfrak C)$ of a set system $\mathfrak C$ on $X$ is the DAG with vertex set $\mathfrak C$ and an arc $A \to B$ whenever $B \subsetneq A$ and no $C \in \mathfrak C$ satisfies $B \subsetneq C \subsetneq A$. $G$ is *regular* if $v \mapsto C_G(v)$ is an isomorphism from $G$ onto $\mathrm{Hasse}(\mathfrak C(G))$. An arc $(u,w)$ is a *shortcut* if another directed $u$–$w$ path exists, and $G$ is *shortcut-free* if it has no shortcut.

**Theorem.** A DAG is regular if and only if it is lca-relevant and shortcut-free.

## Sources

- Marc Hellmuth, Anna Lindeberg and Vincent Moulton, "Regularizing and Normalizing DAGs and Phylogenetic Networks", *Bulletin of Mathematical Biology* 88(11) (2026), 209, Theorem 2.12, <https://doi.org/10.1007/s11538-026-01783-4> (preprint arXiv:2605.21725).
