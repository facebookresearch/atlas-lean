# Near-cograph characterization of level-1 explainable graphs

Throughout, $G=(X,E)$ is a finite simple graph on a **nonempty** vertex set $X$, including the case $|X|=1$.

**Networks.** A *network* on $X$ is a finite DAG $N$ with a unique root (source) and its leaves (sinks) labeled bijectively by $X$; it is *phylogenetic* if no vertex has out-degree $1$ and in-degree at most $1$. A *block* is a maximal connected subgraph of the underlying undirected graph without a cut vertex, including a bridge with its endpoints or an isolated vertex. The network is *level-$k$* if each block $B$ has a top vertex $\max_B$ ancestral to every vertex in $B$ and contains at most $k$ hybrid vertices (vertices of in-degree at least $2$ in $N$) other than $\max_B$. Ancestry includes equality. The *2-lca property* means that every pair of leaves $x,y$ has a unique common ancestor $\mathrm{lca}_N(x,y)$ with no proper descendant also ancestral to both.

**Explained graphs.** Let $t : V^0(N) \to \{0,1\}$ label the inner vertices of a network $N$ with the 2-lca property. For distinct $x,y\in X$, the graph $\mathscr G(N,t) = (X,E)$ has $\{x,y\} \in E$ if and only if $t(\mathrm{lca}_N(x,y)) = 1$; a graph $G$ is *explained* by $(N,t)$ if $G = \mathscr G(N,t)$. Reading $X$ as genes, label $1$ as speciation and label $0$ as duplication, $\mathscr G(N,t)$ is the orthology graph predicted by the labeled network. A graph is *Lev-1-Ex* if some $0/1$-labeled level-1 network explains it.

**Near-cographs and primitive graphs.** A *cograph* is a graph with no induced path $P_4$. A graph $G = (V,E)$ is a *near-cograph* if $|V| = 1$ or $G - v$ is a cograph for some vertex $v$. A *module* is a vertex set $M$ such that each vertex outside $M$ is adjacent to all or none of $M$. A graph is *primitive* if it has at least four vertices and every module is empty, a singleton or the whole vertex set.

A nonempty module is *strong* if every module that meets it contains it or is contained in it. The *non-trivial prime modules* here are strong modules $M$ of size at least two for which $G[M]$ and its complement are both connected; $M=X$ is allowed. Write $\mathbb M_{\max}(G[M])$ for the inclusion-maximal proper strong modules of $G[M]$. Two distinct parts are adjacent in the quotient exactly when some edge joins them.

**Theorem 4.12.** A primitive graph is Lev-1-Ex if and only if it is a near-cograph.

**Theorem 4.19.** A graph $G$ is Lev-1-Ex if and only if, for every non-trivial prime module $M$ of $G$, the quotient graph $G[M]/\mathbb M_{\max}(G[M])$ by the maximal strong submodules is a near-cograph.

**Theorem 4.20.** Equivalently, $G$ is Lev-1-Ex if and only if every primitive induced subgraph of $G$ is a near-cograph.

**Theorem 4.21.** A graph is Lev-1-Ex if and only if it is explained by a *phylogenetic* $0/1$-labeled level-1 network.

**Theorem 4.22.** Whether a graph $G = (X,E)$ is explained by some labeled level-1 network can be decided in $O(|X| + |E|)$ time, and in the affirmative case an explaining $0/1$-labeled level-1 network is constructed within the same time bound.

**Cost convention.** Write $n=|X|$ and $L=n+|E|$. Number vertices from zero. Here linear time means that a single word-RAM program, with fixed natural numbers $c$ and $C>0$, halts within $CL$ steps using words of $\lfloor\log_2 L\rfloor+c+1$ bits, wide enough to address $CL$ words. The input gives $n$ and random access to the lengths and entries of duplicate-free neighbor arrays in any order. Register zero returns the decision bit. On acceptance the first $CL$ memory words contain the network vertex count, root and arc count, the leaf map in input order, a bit per inner vertex in a table indexed by network vertices (leaf slots ignored), and the list of all directed arcs without repetitions. This machine and encoding specify the cost convention here, not a claim about the source's model.

Cographs have no non-trivial prime modules. In the [classical tree case](../../best-match-graphs-and-orthology/graph-representations-of-gene-family-histories/orthology-graphs-of-event-labeled-gene-trees-are-cographs.md), cographs are exactly the graphs explained by labeled trees.

## Sources

- A. Lindeberg, G. E. Scholz, N. Wieseke, M. Hellmuth, "Orthology and Near-Cographs in the Context of Phylogenetic Networks", *Algorithms for Molecular Biology* 20(1) (2025), 19, Definitions 2.2, 2.6, 3.1 and 4.8, Lemma 4.7, Corollary 4.11, Theorems 3.9, 4.12, 4.19, 4.20, 4.21 and 4.22, <https://doi.org/10.1186/s13015-025-00285-7> (preprint arXiv:2502.08746).
