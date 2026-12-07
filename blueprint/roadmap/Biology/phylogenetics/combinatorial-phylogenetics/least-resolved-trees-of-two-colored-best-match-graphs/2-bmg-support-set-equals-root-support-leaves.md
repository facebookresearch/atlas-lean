# 2-BMG support set equals root support leaves

This page concerns two-colored best match graphs and their least resolved trees. It asks how the leaves attached directly to the root of the least resolved tree can be found from the graph alone, without building the tree, and how these leaves relate to whether the graph is connected.

**Setting.** A leaf-colored rooted tree $(T,\sigma)$ with leaf set $L$ and coloring $\sigma:L\to\{r,s\}$ explains the *best match graph* (BMG) $\mathcal{G}(T,\sigma)$: there is an arc $x\to y$ for $\sigma(x)\ne\sigma(y)$ whenever $\operatorname{lca}_T(x,y)\preceq_T\operatorname{lca}_T(x,y')$ for every leaf $y'$ of color $\sigma(y)$. Here $v\preceq_T u$ means that $u$ lies on the path from the root of $T$ to $v$, and $\operatorname{lca}_T(x,y)$ is the $\preceq_T$-smallest vertex that is an ancestor of both $x$ and $y$. A 2-colored BMG is a BMG whose coloring uses both colors. Every BMG has a unique *least resolved tree* (LRT), the explaining tree from which no inner edge can be contracted without changing the graph. For a vertex $u$ of $T$, $\operatorname{child}_T(u)$ is the set of its children, and the *support leaves* are $S_u=\operatorname{child}_T(u)\cap L$.

A digraph on $L$ is *properly* 2-colored by $\sigma$ if each arc joins two vertices of different colors. For a vertex $x$, $N^+(x)=\{y\in L:(x,y)\text{ is an arc}\}$ is its set of out-neighbors and $N^-(x)=\{y\in L:(y,x)\text{ is an arc}\}$ is its set of in-neighbors. The digraph is *connected* if its underlying undirected graph is connected. For a properly 2-colored digraph $(\mathcal{G},\sigma)$ on $L$, the *umbrella vertices* are

$$U(\mathcal{G},\sigma)=\{x\in L:\ N^+(x)=\{y\in L:\sigma(y)\ne\sigma(x)\}\},$$

the vertices pointing to every vertex of the other color. A *support set* is a maximal $S\subseteq U$ such that $x\in S$ implies $N^-(x)\subseteq S$. Every 2-colored digraph has a unique support set $S(\mathcal{G},\sigma)$ (the union of two such sets is again one), and it is the limit of the decreasing sequence $S^{(0)}=U$, $S^{(k)}=\{x\in S^{(k-1)}:N^-(x)\subseteq S^{(k-1)}\}$.

**Theorem.** Let $(T,\sigma)$ be the LRT of a 2-colored BMG $(\mathcal{G},\sigma)$ with root $\rho$. Then $S_\rho=S(\mathcal{G},\sigma)$. In particular $S(\mathcal{G},\sigma)\ne\emptyset$ if and only if $\mathcal{G}$ is connected.

## Expansion

In the LRT of a 2-colored BMG an inner vertex $v\ne\rho$ has two colors below it, and since each subtree of the LRT explains a connected BMG, some child of $v$ carries a single color and is therefore a leaf. A leaf $x$ hanging directly from the root has the root as last common ancestor with every leaf of the other color, so it best-matches all of them and lies in $U$; any in-neighbor of $x$ must likewise reach $x$ at the root, so it is also attached to $\rho$, giving closure under in-neighbors. Conversely, a leaf deeper in the tree is either not an umbrella vertex (some leaf of the other colour outside its subtree is not its best match) or, if it is one, has an in-neighbor in its subtree whose best matches stop below the root; either way the iterated pruning removes it.

## Sources

- D. Schaller, M. Geiß, M. Hellmuth, P. F. Stadler, "Least resolved trees for two-colored best match graphs", arXiv:2101.07000 (2021), Section 4, Theorem 4, <https://doi.org/10.48550/arXiv.2101.07000>.
