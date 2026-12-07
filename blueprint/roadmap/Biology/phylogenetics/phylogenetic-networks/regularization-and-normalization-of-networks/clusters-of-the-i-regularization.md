# Clusters of the i-regularization

This page describes the set of clusters of the $i$-regularization of a DAG in terms of the clusters of the original DAG. It also says what this means for the shape of the $i$-regularization and of the full regularization.

**Setting.** A DAG $G$ on $X$ has leaf set $X$; write $v \preceq_G w$ if there is a directed path from $w$ to $v$ in $G$. The *cluster* of a vertex $v$ is $C_G(v) = \{x \in X : x \preceq_G v\}$, and $\mathfrak C(G)$ is the set of clusters. A vertex $v$ is a common ancestor of a non-empty $A \subseteq X$ if $A \subseteq C_G(v)$. It is a least common ancestor (LCA) of $A$ if it is a $\preceq_G$-minimal common ancestor of $A$. $\mathrm{lca}_G(A)$ is *well-defined* if $A$ has exactly one LCA, and then it denotes that vertex. $v$ is a *$k$-lca vertex* if $v = \mathrm{lca}_G(A)$ for some $|A| = k$. An arc $(u,w)$ is a *shortcut* if another directed $u$–$w$ path exists, and $G^-$ deletes all shortcuts. The operator $G \ominus v$ deletes $v$ and joins every parent of $v$ to every child of $v$. For a vertex set $W$, $G \ominus W$ applies this to the vertices of $W$ one after another, and the order does not matter. For $i \ge 1$ the *$i$-regularization* is $\mathrm{reg}_i(G) = (G \ominus W_i)^-$, where $W_i$ is the set of vertices that are not $k$-lca vertices for any $k \le i$. The *regularization* is $\mathrm{reg}(G) = \mathrm{reg}_{|X|}(G)$. Let $\mathfrak C_{\mathrm{lca}}(G) = \{C \in \mathfrak C(G) : \mathrm{lca}_G(C) \text{ well-defined}\}$, and let $\mathfrak C^{i}_{\mathrm{lca}}(G)$ be its members that are the unique inclusion-minimal cluster containing some $A \subseteq X$ with $|A| \le i$. The *Hasse diagram* $\mathrm{Hasse}(\mathfrak C)$ of a set system $\mathfrak C$ on $X$ is the DAG with vertex set $\mathfrak C$ and an arc $A \to B$ whenever $B \subsetneq A$ and no $C \in \mathfrak C$ satisfies $B \subsetneq C \subsetneq A$. $\simeq$ denotes isomorphism of DAGs.

**Theorem.** For every DAG $G$ on $X$ and every integer $i \ge 1$, $\mathfrak C(\mathrm{reg}_i(G)) = \mathfrak C^{i}_{\mathrm{lca}}(G)$, hence $\mathrm{reg}_i(G) \simeq \mathrm{Hasse}(\mathfrak C^{i}_{\mathrm{lca}}(G))$; in particular $\mathrm{reg}(G) \simeq \mathrm{Hasse}(\mathfrak C_{\mathrm{lca}}(G))$.

## Expansion

Removing a non-lca vertex with $\ominus$ never changes which leaf sets have a unique LCA, so the surviving vertices are exactly the LCAs of the clusters in $\mathfrak C^{i}_{\mathrm{lca}}(G)$; each such LCA is the unique vertex realising its cluster. Deleting shortcuts then leaves precisely the cover relations of the cluster order, which is the Hasse diagram.

## Sources

- Marc Hellmuth, Anna Lindeberg and Vincent Moulton, "Regularizing and Normalizing DAGs and Phylogenetic Networks", *Bulletin of Mathematical Biology* 88(11) (2026), 209, Theorem 3.5 and Theorem 3.8 (first part), <https://doi.org/10.1007/s11538-026-01783-4> (preprint arXiv:2605.21725).
