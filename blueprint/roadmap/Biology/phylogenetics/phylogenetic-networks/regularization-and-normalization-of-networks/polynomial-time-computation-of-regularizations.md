# Polynomial-time computation of regularizations

This page concerns the cost of computing the regularization and the $i$-regularization of a given DAG.

**Setting.** A DAG $G$ on $X$ has leaf set $X$; write $v \preceq_G w$ if there is a directed path from $w$ to $v$ in $G$. The *cluster* of a vertex $v$ is $C_G(v) = \{x \in X : x \preceq_G v\}$. A vertex $v$ is a common ancestor of a non-empty $A \subseteq X$ if $A \subseteq C_G(v)$. It is a least common ancestor (LCA) of $A$ if it is a $\preceq_G$-minimal common ancestor of $A$. $\mathrm{lca}_G(A)$ is *well-defined* if $A$ has exactly one LCA, and then it denotes that vertex. $v$ is a *$k$-lca vertex* if $v = \mathrm{lca}_G(A)$ for some $|A| = k$. An arc $(u,w)$ is a *shortcut* if another directed $u$–$w$ path exists, and $G^-$ deletes all shortcuts. The operator $G \ominus v$ deletes $v$ and joins every parent of $v$ to every child of $v$. For a vertex set $W$, $G \ominus W$ applies this to the vertices of $W$ one after another, and the order does not matter. For $i \ge 1$ the *$i$-regularization* is $\mathrm{reg}_i(G) = (G \ominus W_i)^-$, where $W_i$ is the set of vertices that are not $k$-lca vertices for any $k \le i$. The *regularization* is $\mathrm{reg}(G) = \mathrm{reg}_{|X|}(G)$.

**Proposition.** Let $G$ be a DAG on $X$. Then $\mathrm{reg}(G)$ is computable in polynomial time, and so is $\mathrm{reg}_i(G)$ for fixed $i$.

## Sources

- Marc Hellmuth, Anna Lindeberg and Vincent Moulton, "Regularizing and Normalizing DAGs and Phylogenetic Networks", *Bulletin of Mathematical Biology* 88(11) (2026), 209, Proposition 3.9, <https://doi.org/10.1007/s11538-026-01783-4> (preprint arXiv:2605.21725).
