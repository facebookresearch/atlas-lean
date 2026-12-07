# Binet compatibility reduces to level-1 networks

This page asks whether testing a collection of binary level-1 binets for compatibility with some binary network can be restricted to binary level-1 networks.

**Setting.** A phylogenetic network $N$ on a finite set $X$ is a rooted acyclic digraph with leaves bijectively labelled by $X$ and no vertex of in- and out-degree $1$. An interior vertex is a *tree vertex* if it has in-degree $1$, and a *reticulation* if its in-degree is greater than $1$. $N$ is *binary* if the root and tree vertices have out-degree $2$ and reticulations have in-degree $2$ and out-degree $1$. It is *level-1* if each biconnected component (each maximal subgraph without a vertex whose removal disconnects the underlying undirected graph) contains at most one reticulation. A *stable ancestor* of $U \subseteq V(N)$ is a vertex outside $U$ lying on every root-to-$U$ path. The lowest one is $\mathrm{LSA}(U)$. The *subnet* $N|_Y$ keeps the vertices on paths from $\mathrm{LSA}(Y)$ to $Y$, and suppresses degree-two vertices and parallel arcs. $N$ *displays* a network $N'$ if $N' = N|_Y$ for some $Y \subseteq X$. A network displays a collection of networks if it displays each of them. A **binet** is a network with two leaves. On $\{x, y\}$ there are exactly three binary level-1 binets: the tree type $T(x,y)$ and the reticulate types $R(x;y)$ and $R(y;x)$. In $R(x;y)$, the leaf $y$ lies below the reticulation. A collection of binets is *thin* if it has at most one binet per pair, and *compatible* if some binary network displays all of them.

**Theorem.** A thin collection of binary level-1 binets is displayed by some binary network if and only if it is displayed by some binary level-1 network.

## Expansion

Let $D_{\mathcal B}$ be the digraph on $X$ with an arc $(x,y)$ whenever $T(x,y) \in \mathcal B$ or $R(x;y) \in \mathcal B$. Any network displaying $\mathcal B$ induces a split of $X$. This split is either crossed only by tree-type binets, or has all crossing reticulate binets pointing into one side, which is a sink set of $D_{\mathcal B}$. Both sides are then realized recursively by level-1 networks. These are joined either at a tree root, $T(N_A, N_B)$, or under a single reticulation, $R(N_A; N_B)$, and the result displays $\mathcal B$. Induction on $|X|$ gives the reduction.

## Sources

- L. van Iersel, V. Moulton, E. de Swart, T. Wu, "Binets: fundamental building blocks for phylogenetic networks", Bulletin of Mathematical Biology 79(5) (2017) 1135–1154, Theorem 3, <https://doi.org/10.1007/s11538-017-0275-4>, PMCID PMC5488434.
