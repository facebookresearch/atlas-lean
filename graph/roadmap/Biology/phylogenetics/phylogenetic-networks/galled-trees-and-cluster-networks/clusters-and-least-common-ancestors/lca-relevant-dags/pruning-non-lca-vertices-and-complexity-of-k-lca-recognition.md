# Pruning non-lca vertices

**Setting.** $G=(V,E)$ is a DAG with leaf set $X$; clusters $C_G(v)$, the ancestor order $\preceq_G$, $\mathrm{LCA}_G(A)$ and $\mathrm{lca}_G(A)$ are as in the characterization of lca-relevant DAGs. For $k\ge 1$, $v$ is a *$k$-lca vertex* if $v=\mathrm{lca}_G(A)$ for some $A\subseteq X$ with $|A|=k$ ($k$-LCA analogously), and for $\mathscr{I}\subseteq\{1,\dots,|X|\}$ with $1\in\mathscr{I}$, $G$ is $\mathscr{I}$-lca-relevant if every vertex is a $k$-lca vertex for some $k\in\mathscr{I}$.

**The $\ominus$ operator.** For $v\in V$, $G\ominus v$ deletes $v$ and adds an arc $(p,q)$ for every parent $p$ and child $q$ of $v$; for $W=\{w_1,\dots,w_\ell\}$, $G\ominus W$ deletes them one after another.

**Statement.** *(Pruning is safe.)* If $W$ is a nonempty set of vertices none of which is an $\mathscr{I}$-lca vertex, then $G\ominus W$ is a DAG on the same leaf set, uses only vertices of $G$, preserves the ancestor relation among its vertices, introduces no new clusters, and satisfies $\mathrm{lca}_{G\ominus W}(A)=\mathrm{lca}_G(A)$ for every $A\subseteq X$ with $|A|\in\mathscr{I}$ for which $\mathrm{lca}_G(A)$ is defined. If $W$ contains all non-$\mathscr{I}$-lca vertices, $G\ominus W$ is $\mathscr{I}$-lca-relevant. The analogous statement holds for LCA vertices, where moreover $\mathrm{LCA}_G(A)$ is preserved for every $A\subseteq X$ with $|A|\in\mathscr{I}$.

## Depends on

- [Characterization of lca-relevant DAGs by clusters](characterization-of-lca-relevant-dags-by-clusters.md)

## Expansion

Removing a vertex with $\ominus$ keeps every path through it, so ancestry among surviving vertices and all clusters are unchanged; a vertex that is not the lca of anything can be removed without changing any lca, which gives the statement by induction over $W$.

## Sources

- Anna Lindeberg and Marc Hellmuth, ["Simplifying and Characterizing DAGs and Phylogenetic Networks via Least Common Ancestor Constraints"](README.md#sources).
