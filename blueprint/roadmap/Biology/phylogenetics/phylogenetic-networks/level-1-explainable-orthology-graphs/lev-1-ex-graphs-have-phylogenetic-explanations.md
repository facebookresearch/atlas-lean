# Lev-1-Ex graphs have phylogenetic explanations

This page asks whether a restriction to phylogenetic level-1 networks changes which graphs $0/1$-labeled level-1 networks can explain. In a phylogenetic network, no vertex has out-degree 1 and in-degree at most 1.

**Networks.** A *network* on a leaf set $X$ is a DAG $N$ with a unique root, which is a vertex of in-degree $0$. Its leaves, the vertices of out-degree $0$, are the elements of $X$. The *inner vertices* are the vertices that are not leaves, and they form the set $V^0(N)$. A network is *phylogenetic* if no vertex has out-degree $1$ and in-degree at most $1$. A vertex $u$ is an *ancestor* of $v$ if $N$ has a directed path from $u$ to $v$, and $u = v$ is allowed. A *hybrid* vertex is a vertex of in-degree greater than $1$. A *block* is a maximal biconnected subgraph of the undirected graph underlying $N$. Its unique maximal vertex $\max_B$ is the vertex of $B$ that is an ancestor of every vertex of $B$. For an integer $k \ge 0$, $N$ is *level-$k$* if every block $B$ contains at most $k$ hybrid vertices other than its unique maximal vertex $\max_B$. $N$ has the *2-lca property* if every pair $x, y \in X$ has a unique lowest common ancestor $\mathrm{lca}_N(x,y)$. This is a common ancestor of $x$ and $y$ such that no other common ancestor of $x$ and $y$ lies below it.

**Explained graphs.** Let $t : V^0(N) \to \{0,1\}$ label the inner vertices of a network $N$ with the 2-lca property. The pair $(N,t)$ is then a *$0/1$-labeled network*. The graph $\mathscr G(N,t) = (X,E)$ has $\{x,y\} \in E$ for distinct $x, y \in X$ if and only if $t(\mathrm{lca}_N(x,y)) = 1$. A graph $G$ is *explained* by $(N,t)$ if $G = \mathscr G(N,t)$. Read $X$ as genes, label $1$ as speciation and label $0$ as duplication. Then $\mathscr G(N,t)$ is the orthology graph that the labeled network predicts. A graph is *Lev-1-Ex* if some $0/1$-labeled level-1 network explains it.

**Theorem.** A graph is Lev-1-Ex if and only if it is explained by a *phylogenetic* $0/1$-labeled level-1 network.

## Sources

- A. Lindeberg, G. E. Scholz, N. Wieseke, M. Hellmuth, "Orthology and Near-Cographs in the Context of Phylogenetic Networks", *Algorithms for Molecular Biology* 20(1) (2025), 19, Theorem 4.21, <https://doi.org/10.1186/s13015-025-00285-7> (preprint arXiv:2502.08746).
