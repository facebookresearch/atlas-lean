# Constrained tree-like map pairs

Suppose every inner vertex must keep a non-transferred child, and vertices with certain event labels may not be the source of a transfer. When can an orthology-type map and a xenology-type map then still be explained by one common tree?

**Setting.** Let $L$ be a finite set of genes, $M$ and $N$ finite sets of labels, $2^N$ the power set of $N$, and $\mathcal L=\{(x,y):x,y\in L,\ x\neq y\}$. All trees are rooted phylogenetic trees on $L$, so every inner vertex has at least two children. For such a tree $T$, $V^0(T)$ and $E(T)$ are its inner vertices and edges. The children of a vertex $v$ are the vertices $u$ below $v$ that are joined to $v$ by an edge $\{v,u\}$. $\mathrm{lca}_T(x,y)$ is the last common ancestor of $x$ and $y$, and $L(T(u))$ is the set of leaves below $u$. Write $\mathcal H(T)$ for the hierarchy of clusters $L(T(u))$ of $T$.

A tree $T$ with inner-vertex labels $t:V^0(T)\to M$ *explains* $\delta:\mathcal L\to M$ if $t(\mathrm{lca}_T(x,y))=\delta(x,y)$ for all $x\neq y$. Such $\delta$ is a *symbolic ultrametric* and has a unique least-resolved (discriminating) tree $(T_\delta,t_\delta)$. An edge labeling $\lambda:E(T)\to 2^N$ *explains* $\varepsilon:\mathcal L\to 2^N$ if, for each $k\in N$, $k\in\varepsilon(x,y)$ exactly when some edge on the path from $\mathrm{lca}_T(x,y)$ to $y$ carries $k$. Such $\varepsilon$ is a *Fitch map*. It records directed horizontal-transfer (xenology) events and has a unique least-resolved tree $(T_\varepsilon,\lambda_\varepsilon)$.

A pair $(\delta,\varepsilon)$ is *tree-like* if a single tree $(T,t,\lambda)$ explains both maps. Its least-resolved tree $(T^*,t^*,\lambda^*)$ has the following parts. $T^*$ is the tree with $\mathcal H(T^*)=\mathcal H(T_\delta)\cup\mathcal H(T_\varepsilon)$. The vertex labels satisfy $t^*(\mathrm{lca}_{T^*}(x,y))=\delta(x,y)$ for all $(x,y)\in\mathcal L$. The edge above a vertex $v$ of $T^*$ carries the label of the edge above $v'$ in $T_\varepsilon$ when $L(T^*(v))=L(T_\varepsilon(v'))$, and carries $\emptyset$ otherwise.

Fix $M_\emptyset\subseteq M$. A tree $(T,t,\lambda)$ satisfies condition (C) if a transfer must leave a non-transferred child at every inner vertex: every $v\in V^0(T)$ has a child $u$ with $\lambda(\{v,u\})=\emptyset$. It satisfies condition (C1) if vertices with labels in $M_\emptyset$ carry no transfer on their child edges: if $t(v)\in M_\emptyset$, then $\lambda(\{v,u\})=\emptyset$ for every child $u$ of $v$.

**Theorem.** Let $\delta:\mathcal L\to M$, $\varepsilon:\mathcal L\to 2^N$ and $M_\emptyset\subseteq M$, and consider conditions (C) and (C1). Then $(\delta,\varepsilon)$ is explained by a tree satisfying both iff it is tree-like and its least-resolved tree $(T^*,t^*,\lambda^*)$ satisfies (C) and (C1).

## Sources

- Marc Hellmuth, Mira Michel, Nikolai N. Nøjgaard, David Schaller and Peter F. Stadler, "Combining Orthology and Xenology Data in a Common Phylogenetic Tree", in *Lecture Notes in Computer Science*, Springer International Publishing, 2021, 53–64, <https://doi.org/10.1007/978-3-030-91814-9_5>. Preprint version: arXiv:2107.01893 (2021), Theorem 3, <https://doi.org/10.48550/arXiv.2107.01893>.
