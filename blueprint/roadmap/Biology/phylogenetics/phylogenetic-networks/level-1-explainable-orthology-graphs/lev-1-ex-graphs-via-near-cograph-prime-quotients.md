# Lev-1-Ex graphs via near-cograph prime quotients

This page describes the graphs that $0/1$-labeled level-1 networks explain, in terms of the modular decomposition of the graph. The question is which condition on the prime modules, and on their quotient graphs, decides whether a level-1 explanation exists.

**Networks.** A *network* on a leaf set $X$ is a DAG $N$ with a unique root, which is a vertex of in-degree $0$. Its leaves, the vertices of out-degree $0$, are the elements of $X$. The *inner vertices* are the vertices that are not leaves, and they form the set $V^0(N)$. A vertex $u$ is an *ancestor* of $v$ if $N$ has a directed path from $u$ to $v$, and $u = v$ is allowed. A *hybrid* vertex is a vertex of in-degree greater than $1$. A *block* is a maximal biconnected subgraph of the undirected graph underlying $N$. Its unique maximal vertex $\max_B$ is the vertex of $B$ that is an ancestor of every vertex of $B$. For an integer $k \ge 0$, $N$ is *level-$k$* if every block $B$ contains at most $k$ hybrid vertices other than its unique maximal vertex $\max_B$. $N$ has the *2-lca property* if every pair $x, y \in X$ has a unique lowest common ancestor $\mathrm{lca}_N(x,y)$. This is a common ancestor of $x$ and $y$ such that no other common ancestor of $x$ and $y$ lies below it.

**Explained graphs.** Let $t : V^0(N) \to \{0,1\}$ label the inner vertices of a network $N$ with the 2-lca property. The pair $(N,t)$ is then a *$0/1$-labeled network*. The graph $\mathscr G(N,t) = (X,E)$ has $\{x,y\} \in E$ for distinct $x, y \in X$ if and only if $t(\mathrm{lca}_N(x,y)) = 1$. A graph $G$ is *explained* by $(N,t)$ if $G = \mathscr G(N,t)$. Read $X$ as genes, label $1$ as speciation and label $0$ as duplication. Then $\mathscr G(N,t)$ is the orthology graph that the labeled network predicts. A graph is *Lev-1-Ex* if some $0/1$-labeled level-1 network explains it.

**Near-cographs.** Let $G = (V,E)$ be a graph and let $v \in V$. Then $G - v$ is the graph obtained by deleting $v$ and its incident edges. For $W \subseteq V$, the *induced subgraph* $G[W]$ has vertex set $W$ and the edges of $G$ with both ends in $W$. A *cograph* is a graph with no induced path $P_4$ on four vertices. A graph $G = (V,E)$ is a *near-cograph* if $|V| = 1$ or $G - v$ is a cograph for some vertex $v$.

**Prime modules and quotient graphs.** A *module* of $G$ is a non-empty vertex set $M$ such that every vertex outside $M$ is adjacent to all of $M$ or to none of $M$. Two sets *overlap* if they intersect and neither set contains the other. A module is *strong* if it does not overlap any other module of $G$. A strong module $M$ is *prime* if $G[M]$ and its complement $\overline{G[M]}$ are both connected. A prime module is *non-trivial* if it has more than one vertex. For a strong module $M$, $\mathbb M_{\max}(G[M])$ is the set of *maximal strong submodules* of $M$. These are the inclusion-maximal strong modules of $G$ that are properly contained in $M$, that is, the children of $M$ in the modular decomposition tree, and they partition $M$. The *quotient graph* $G[M]/\mathbb M_{\max}(G[M])$ has the elements of $\mathbb M_{\max}(G[M])$ as its vertices. Two distinct elements $M_1$ and $M_2$ are adjacent if the vertices of $M_1$ are adjacent to the vertices of $M_2$. Because both sets are modules, this holds for all such pairs of vertices or for none.

**Theorem.** A graph $G$ is Lev-1-Ex if and only if, for every non-trivial prime module $M$ of $G$, the quotient graph $G[M]/\mathbb M_{\max}(G[M])$ by the maximal strong submodules is a near-cograph.

## Expansion

For general graphs, the modular decomposition tree is built first. Each prime vertex is then replaced by a network that explains its quotient, which gives a prime-vertex replacement network (Proposition 4.17 and Lemma 4.18). The result stays level-1 when every quotient is a near-cograph.

## Sources

- A. Lindeberg, G. E. Scholz, N. Wieseke, M. Hellmuth, "Orthology and Near-Cographs in the Context of Phylogenetic Networks", *Algorithms for Molecular Biology* 20(1) (2025), 19, Theorem 4.19, <https://doi.org/10.1186/s13015-025-00285-7> (preprint arXiv:2502.08746).
