# Display in stable networks via injective maps

This page asks which phylogenetic trees a stable phylogenetic network displays. It describes them through leaf selections ($X$-sets) in the network's un-fold, a single multi-labelled tree, and through the way these selections fold back onto the vertices of the network.

**Setting.** Let $X$ be a finite set with $|X|\ge3$. A phylogenetic network $N$ on $X$ is a rooted DAG with leaf set $X$ in which non-leaf tree vertices (vertices of in-degree at most one) have out-degree two and hybrid vertices (in-degree at least two) have out-degree one. A phylogenetic tree on $X$ is a phylogenetic network on $X$ without hybrid vertices. A MUL-tree $\mathcal M=(M,\mu)$ on $X$ is a rooted tree $M$ with no vertex of in-degree and out-degree one, in which every leaf carries exactly one label in $X$ and labels may repeat. For a vertex $u$ of $M$, the sub-MUL-tree at $u$ consists of $u$, all vertices below it and their labels. The **un-fold** $\mathcal U(N)=(M,\mu)$ of $N$ is the multi-labelled tree (MUL-tree) whose vertices are the directed paths from the root of $N$ ending at tree vertices, with each leaf labelled by the endpoint of its path. The **fold-up** $F(\mathcal M)$ of a MUL-tree identifies vertices with isomorphic sub-MUL-trees. $N$ is **stable** if $F(\mathcal U(N))\cong N$. On $V(\mathcal M)$ let $u\sim v$ if $u=v$ or the sub-MUL-trees at $u$ and $v$ are isomorphic, with projection $p_{\mathcal M}:V(\mathcal M)\to V(\mathcal M)/\sim$. For stable $N$ there is a bijection $\kappa_N$ from the tree vertices of $N$ to $V(\mathcal U(N))/\sim$.

An **$X$-set** of $\mathcal M$ is a set $C$ of leaves containing exactly one leaf labelled $x$ for every $x\in X$. It spans a subtree $M_C^+$ (all vertices on paths from $r_C=\mathrm{lca}_M(C)$ to $C$). Suppressing its vertices of in-degree and out-degree one gives a phylogenetic tree $M_C$. A tree $T$ on $X$ is **endorsed** by $\mathcal M$ via $C$ if $T\cong M_C$. Let $\xi_C^+:V(M_C^+)\to V(\mathcal M)$ send each vertex of $M_C^+$ to itself as a vertex of $\mathcal M$. Write $\overline{\xi_C^+}=p_{\mathcal M}\circ\xi_C^+:V(M_C^+)\to V(\mathcal M)/\sim$ for the induced map. $N$ *displays* $T$ if a subgraph of $N$ is a subdivision of $T$.

**Theorem.** Let $N$ be a stable phylogenetic network on $X$ and $T$ a phylogenetic tree on $X$. Then $T$ is displayed by $N$ if and only if there is an $X$-set $C$ of $\mathcal U(N)$ that endorses $T$ such that $\overline{\xi_C^+}$ is injective.

Thus displaying by a stable network becomes a property of leaf selections in a single MUL-tree: injectivity says the selected copies never reuse a vertex of $N$.

## Expansion

Vertices of $\mathcal U(N)$ are root paths of $N$. For a stable network, two vertices are equivalent under $\sim$ exactly when their paths end at the same tree vertex of $N$ (Lemma 3.1). An $X$-set picks one root path per leaf. The subtree $M_C^+$ is then a union of root paths, and its image in $V(\mathcal M)/\sim\cong$ tree vertices of $N$ is the set of vertices these paths visit. If no two vertices of $M_C^+$ fold to the same vertex, the paths form an embedded subdivision of $M_C$ in $N$. Conversely, an embedding gives such paths.

## Sources

- Katharina T. Huber and Guillaume E. Scholz, "Phylogenetic networks that are their own fold-ups", arXiv (2018), Section 4 "Displaying and endorsing phylogenetic trees" (Theorem 4.2), <https://doi.org/10.48550/arXiv.1804.01841> Published version: Advances in Applied Mathematics 113 (2020) 101959, <https://doi.org/10.1016/j.aam.2019.101959>.
