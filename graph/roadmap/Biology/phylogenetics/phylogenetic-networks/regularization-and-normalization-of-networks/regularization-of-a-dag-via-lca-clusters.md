# Regularization of a DAG via LCA clusters

Let $G$ be a finite directed acyclic graph (DAG) with leaf set $X$, the vertices of out-degree zero. Write $u\preceq_G v$ when a directed path from $v$ to $u$ exists, allowing a path of length zero. The cluster $C_G(v)$ consists of the leaves $x\preceq_G v$; write $\mathfrak C(G)$ for the set of these clusters.

For nonempty $A\subseteq X$, the least common ancestors of $A$ are the $\preceq_G$-minimal vertices $v$ with $A\subseteq C_G(v)$. If there is exactly one, denote it by $\mathrm{lca}_G(A)$. For $k\ge 1$, a *$k$-lca vertex* is $\mathrm{lca}_G(A)$ for some $k$-element subset $A$ of $X$. For an integer $i\ge 1$, let $W_i$ consist of the vertices that are not $k$-lca vertices for any $1\le k\le i$. The DAG is *$i$-lca-relevant* if $W_i$ is empty.

The **$i$-regularization** of $G$ is

$$
\mathrm{reg}_i(G)=(G\ominus W_i)^-.
$$

Here $\ominus W_i$ deletes the vertices of $W_i$ one at a time, joining every parent of each deleted vertex to every child of that vertex. The superscript $-$ removes every shortcut, an arc whose endpoints are also joined in the same direction by a path of length at least two. For $X\ne\varnothing$, the **regularization** is $\mathrm{reg}(G)=\mathrm{reg}_{|X|}(G)$.

Write $\mathfrak C_{\mathrm{lca}}(G)$ for the clusters $C\in\mathfrak C(G)$ for which $\mathrm{lca}_G(C)$ is defined. Its subfamily $\mathfrak C^i_{\mathrm{lca}}(G)$ consists of those $C$ for which some $A\subseteq X$ with $|A|\le i$ has $C$ as the unique inclusion-minimal member of the **full** family $\{D\in\mathfrak C(G):A\subseteq D\}$.

## Depends on

- [Pruning non-lca vertices and complexity of k-lca recognition](../galled-trees-and-cluster-networks/clusters-and-least-common-ancestors/lca-relevant-dags/pruning-non-lca-vertices-and-complexity-of-k-lca-recognition.md)

## Remarks

The source's claims beyond the statement above.

A DAG is regular if the cluster map is an isomorphism onto the Hasse diagram of its clusters, with arcs from larger clusters to immediately smaller ones. For the characterization by lca-relevance and absence of shortcuts, see [Characterization of lca-relevant DAGs by clusters](../galled-trees-and-cluster-networks/clusters-and-least-common-ancestors/lca-relevant-dags/characterization-of-lca-relevant-dags-by-clusters.md), statement 4; see also Hellmuth, Lindeberg and Moulton, Theorem 2.12 (not read; unverified).

Hellmuth, Lindeberg and Moulton give the following descriptions of regularization in Theorems 3.3, 3.5 and 3.8 (not read; unverified):

- $\mathrm{reg}_i(G)$ is a regular, $i$-lca-relevant DAG on the same leaf set $X$. For $X\ne\varnothing$, $G$ is regular exactly when $\mathrm{reg}(G)=G$.
- The clusters of $\mathrm{reg}_i(G)$ are precisely $\mathfrak C^i_{\mathrm{lca}}(G)$, and $\mathrm{reg}_i(G)$ is isomorphic to the Hasse diagram of this family. For $X\ne\varnothing$, $\mathrm{reg}(G)$ is isomorphic to the Hasse diagram of $\mathfrak C_{\mathrm{lca}}(G)$.
- For $X\ne\varnothing$, $\mathrm{reg}(G)$ is isomorphic to the Hasse diagram of $\mathfrak C(G)$ exactly when $\mathrm{lca}_G(C_G(v))$ is defined for every vertex $v$ (the cluster-lca property).

Hellmuth, Lindeberg and Moulton, Proposition 3.9 (not read; unverified), give polynomial-time computability of $\mathrm{reg}(G)$ for $X\ne\varnothing$ and of $\mathrm{reg}_i(G)$ for each fixed $i$.

## Sources

- Marc Hellmuth, Anna Lindeberg and Vincent Moulton, "Regularizing and Normalizing DAGs and Phylogenetic Networks", *Bulletin of Mathematical Biology* 88(11) (2026), 209, Definition of regularization (Section 3), Theorems 2.12, 3.3, 3.5 and 3.8, Proposition 3.9, <https://doi.org/10.1007/s11538-026-01783-4> (preprint arXiv:2605.21725).
