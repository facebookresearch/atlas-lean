# Primitive graphs: Lev-1-Ex iff near-cograph

This page asks which primitive graphs can be explained by $0/1$-labeled level-1 networks. Primitive graphs have only trivial modules. They are the pieces that modular decomposition cannot split further, and they are never cographs, so no labeled tree explains them.

**Networks.** A *network* on a leaf set $X$ is a DAG $N$ with a unique root, which is a vertex of in-degree $0$. Its leaves, the vertices of out-degree $0$, are the elements of $X$. The *inner vertices* are the vertices that are not leaves, and they form the set $V^0(N)$. A vertex $u$ is an *ancestor* of $v$ if $N$ has a directed path from $u$ to $v$, and $u = v$ is allowed. A *hybrid* vertex is a vertex of in-degree greater than $1$. A *block* is a maximal biconnected subgraph of the undirected graph underlying $N$. Its unique maximal vertex $\max_B$ is the vertex of $B$ that is an ancestor of every vertex of $B$. For an integer $k \ge 0$, $N$ is *level-$k$* if every block $B$ contains at most $k$ hybrid vertices other than its unique maximal vertex $\max_B$. $N$ has the *2-lca property* if every pair $x, y \in X$ has a unique lowest common ancestor $\mathrm{lca}_N(x,y)$. This is a common ancestor of $x$ and $y$ such that no other common ancestor of $x$ and $y$ lies below it.

**Explained graphs.** Let $t : V^0(N) \to \{0,1\}$ label the inner vertices of a network $N$ with the 2-lca property. The pair $(N,t)$ is then a *$0/1$-labeled network*. The graph $\mathscr G(N,t) = (X,E)$ has $\{x,y\} \in E$ for distinct $x, y \in X$ if and only if $t(\mathrm{lca}_N(x,y)) = 1$. A graph $G$ is *explained* by $(N,t)$ if $G = \mathscr G(N,t)$. Read $X$ as genes, label $1$ as speciation and label $0$ as duplication. Then $\mathscr G(N,t)$ is the orthology graph that the labeled network predicts. A graph is *Lev-1-Ex* if some $0/1$-labeled level-1 network explains it.

**Near-cographs and primitive graphs.** Let $G = (V,E)$ be a graph and let $v \in V$. Then $G - v$ is the graph obtained by deleting $v$ and its incident edges. A *cograph* is a graph with no induced path $P_4$ on four vertices. A graph $G = (V,E)$ is a *near-cograph* if $|V| = 1$ or $G - v$ is a cograph for some vertex $v$. A *module* of $G$ is a non-empty vertex set $M$ such that every vertex outside $M$ is adjacent to all of $M$ or to none of $M$. The set $V$ and the singletons $\{v\}$ are the *trivial* modules. A graph is *primitive* if it has at least four vertices and only trivial modules.

**Theorem.** A primitive graph is Lev-1-Ex if and only if it is a near-cograph.

## Expansion

If a primitive graph is explained by a level-1 network, one can take the network to have a single non-trivial block whose unique hybrid is a leaf $z$ (Lemma 4.7). Deleting $z$ leaves a tree explanation, so $G - z$ is a cograph. Conversely, suppose that $G - z$ is a cograph explained by a labeled tree. Graft $z$ below a new hybrid vertex, and place its parents so that the lowest common ancestors of $z$ with the other leaves carry the required labels. This gives a level-1 explanation (Theorem 3.9 and Corollary 4.11).

## Sources

- A. Lindeberg, G. E. Scholz, N. Wieseke, M. Hellmuth, "Orthology and Near-Cographs in the Context of Phylogenetic Networks", *Algorithms for Molecular Biology* 20(1) (2025), 19, Theorem 4.12, <https://doi.org/10.1186/s13015-025-00285-7> (preprint arXiv:2502.08746).
