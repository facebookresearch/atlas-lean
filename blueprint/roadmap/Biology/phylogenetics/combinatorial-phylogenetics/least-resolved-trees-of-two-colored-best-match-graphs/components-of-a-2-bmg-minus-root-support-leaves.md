# Components of a 2-BMG minus root support leaves

This page concerns a two-colored best match graph and its least resolved tree. It asks what remains of the graph once the leaves attached directly to the root of that tree are deleted, and how the pieces of the remaining graph relate to the subtrees that hang below the root.

**Setting.** A leaf-colored rooted tree $(T,\sigma)$ with leaf set $L$ and coloring $\sigma:L\to\{r,s\}$ explains the *best match graph* (BMG) $\mathcal{G}(T,\sigma)$: there is an arc $x\to y$ for $\sigma(x)\ne\sigma(y)$ whenever $\operatorname{lca}_T(x,y)\preceq_T\operatorname{lca}_T(x,y')$ for every leaf $y'$ of color $\sigma(y)$. Here $v\preceq_T u$ means that $u$ lies on the path from the root of $T$ to $v$, and $\operatorname{lca}_T(x,y)$ is the $\preceq_T$-smallest vertex that is an ancestor of both $x$ and $y$. A 2-colored BMG is a BMG whose coloring uses both colors. Every BMG has a unique *least resolved tree* (LRT), the explaining tree from which no inner edge can be contracted without changing the graph. For a vertex $u$ of $T$, $\operatorname{child}_T(u)$ is the set of its children, and the *support leaves* are $S_u=\operatorname{child}_T(u)\cap L$.

The root of $T$ is $\rho$. For a vertex $v$ of $T$, $T(v)$ is the subtree of $T$ rooted at $v$, and $\sigma|$ is the restriction of $\sigma$ to its leaves, so $\mathcal{G}(T(v),\sigma|)$ is the BMG explained by that subtree. The *inner children* of $\rho$ are the children of $\rho$ that are not leaves, that is, $\operatorname{child}_T(\rho)\setminus S_\rho$. The graph $\mathcal{G}-S_\rho$ is the subgraph of $\mathcal{G}$ induced by $L\setminus S_\rho$, with $\sigma$ restricted to it, and a *connected component* is a maximal subgraph whose underlying undirected graph is connected.

**Lemma.** Let $(T,\sigma)$ be the LRT of a 2-colored BMG $(\mathcal{G},\sigma)$ with root $\rho$, and consider the connected components of $\mathcal{G}-S_\rho$; these components are exactly the BMGs $\mathcal{G}(T(v),\sigma|)$ for the inner children $v$ of $\rho$.

## Sources

- D. Schaller, M. Geiß, M. Hellmuth, P. F. Stadler, "Least resolved trees for two-colored best match graphs", arXiv:2101.07000 (2021), Section 3, Lemma on removing the support leaves of the root (lem:remove-support-leaves), <https://doi.org/10.48550/arXiv.2101.07000>.
