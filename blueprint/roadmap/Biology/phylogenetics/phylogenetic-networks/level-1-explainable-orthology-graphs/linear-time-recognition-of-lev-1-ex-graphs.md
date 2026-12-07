# Linear-time recognition of Lev-1-Ex graphs

This page is about an algorithm. It decides whether a given graph is explained by a $0/1$-labeled level-1 network, and it builds such a network when one exists. The page gives the running time of this algorithm in terms of the numbers of vertices and edges.

**Networks.** A *network* on a leaf set $X$ is a DAG $N$ with a unique root, which is a vertex of in-degree $0$. Its leaves, the vertices of out-degree $0$, are the elements of $X$. The *inner vertices* are the vertices that are not leaves, and they form the set $V^0(N)$. A vertex $u$ is an *ancestor* of $v$ if $N$ has a directed path from $u$ to $v$, and $u = v$ is allowed. A *hybrid* vertex is a vertex of in-degree greater than $1$. A *block* is a maximal biconnected subgraph of the undirected graph underlying $N$. Its unique maximal vertex $\max_B$ is the vertex of $B$ that is an ancestor of every vertex of $B$. For an integer $k \ge 0$, $N$ is *level-$k$* if every block $B$ contains at most $k$ hybrid vertices other than its unique maximal vertex $\max_B$. $N$ has the *2-lca property* if every pair $x, y \in X$ has a unique lowest common ancestor $\mathrm{lca}_N(x,y)$. This is a common ancestor of $x$ and $y$ such that no other common ancestor of $x$ and $y$ lies below it.

**Explained graphs.** Let $t : V^0(N) \to \{0,1\}$ label the inner vertices of a network $N$ with the 2-lca property. The pair $(N,t)$ is then a *$0/1$-labeled network*, also called a *labeled* network. The graph $\mathscr G(N,t) = (X,E)$ has $\{x,y\} \in E$ for distinct $x, y \in X$ if and only if $t(\mathrm{lca}_N(x,y)) = 1$. A graph $G$ is *explained* by $(N,t)$ if $G = \mathscr G(N,t)$. Read $X$ as genes, label $1$ as speciation and label $0$ as duplication. Then $\mathscr G(N,t)$ is the orthology graph that the labeled network predicts. For a graph $G = (X,E)$, $|X|$ is its number of vertices and $|E|$ is its number of edges.

**Theorem.** Whether a graph $G = (X,E)$ is explained by some labeled level-1 network can be decided in $O(|X| + |E|)$ time, and in the affirmative case an explaining $0/1$-labeled level-1 network is constructed within the same time bound.

## Expansion

The algorithm first builds the modular decomposition tree. It then replaces each prime vertex by a network that explains its quotient, which gives a prime-vertex replacement network (Proposition 4.17 and Lemma 4.18). The result stays level-1 when every quotient is a near-cograph. Linear time follows because modular decomposition runs in linear time, and cograph recognition runs in linear time on each quotient.

## Sources

- A. Lindeberg, G. E. Scholz, N. Wieseke, M. Hellmuth, "Orthology and Near-Cographs in the Context of Phylogenetic Networks", *Algorithms for Molecular Biology* 20(1) (2025), 19, Theorem 4.22, <https://doi.org/10.1186/s13015-025-00285-7> (preprint arXiv:2502.08746).
