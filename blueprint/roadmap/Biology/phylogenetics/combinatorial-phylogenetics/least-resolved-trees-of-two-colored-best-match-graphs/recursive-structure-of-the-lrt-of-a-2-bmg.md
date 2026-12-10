# Recursive structure of the LRT of a 2-BMG

This page concerns the least resolved tree of a two-colored best match graph. It asks what the children of the root of that tree are, described in terms of the graph, so that the tree can be built recursively from the graph.

**Setting.** A leaf-colored rooted tree $(T,\sigma)$ with leaf set $L$ and coloring $\sigma:L\to\{r,s\}$ explains the *best match graph* (BMG) $\mathcal{G}(T,\sigma)$: there is an arc $x\to y$ for $\sigma(x)\ne\sigma(y)$ whenever $\operatorname{lca}_T(x,y)\preceq_T\operatorname{lca}_T(x,y')$ for every leaf $y'$ of color $\sigma(y)$. Here $v\preceq_T u$ means that $u$ lies on the path from the root of $T$ to $v$, and $\operatorname{lca}_T(x,y)$ is the $\preceq_T$-smallest vertex that is an ancestor of both $x$ and $y$. A 2-colored BMG is a BMG whose coloring uses both colors. Every BMG has a unique *least resolved tree* (LRT), the explaining tree from which no inner edge can be contracted without changing the graph. For a vertex $u$ of $T$, $\operatorname{child}_T(u)$ is the set of its children, and the *support leaves* are $S_u=\operatorname{child}_T(u)\cap L$.

The root of $T$ is $\rho$. The graph $\mathcal{G}-S_\rho$ is the subgraph of $\mathcal{G}$ induced by $L\setminus S_\rho$, with $\sigma$ restricted to it, and a *connected component* is a maximal subgraph whose underlying undirected graph is connected.

**Proposition.** Let $(T,\sigma)$ be the LRT of a 2-colored BMG $(\mathcal{G},\sigma)$ with root $\rho$. Each child of $\rho$ is either a support leaf in $S_\rho$ or the root of the LRT of a connected component of $\mathcal{G}-S_\rho$.

## Sources

- D. Schaller, M. Geiß, M. Hellmuth, P. F. Stadler, "Least resolved trees for two-colored best match graphs", arXiv:2101.07000 (2021), Section 3, Corollary on the recursive structure of the LRT (cor:lrt-recurse), <https://doi.org/10.48550/arXiv.2101.07000>.
