# Recursive typed-split test for level-1 binets

This page gives a recursive test for whether a thin collection of binary level-1 binets is displayed by a binary level-1 network. The test uses splits of the leaf set read off a digraph built from the binets.

**Setting.** A phylogenetic network $N$ on a finite set $X$ is a rooted acyclic digraph with leaves bijectively labelled by $X$ and no vertex of in- and out-degree $1$. An interior vertex is a *tree vertex* if it has in-degree $1$, and a *reticulation* if its in-degree is greater than $1$. $N$ is *binary* if the root and tree vertices have out-degree $2$ and reticulations have in-degree $2$ and out-degree $1$. It is *level-1* if each biconnected component contains at most one reticulation. A *stable ancestor* of $U \subseteq V(N)$ is a vertex outside $U$ lying on every root-to-$U$ path. The lowest one is $\mathrm{LSA}(U)$. The *subnet* $N|_Y$ keeps the vertices on paths from $\mathrm{LSA}(Y)$ to $Y$, and suppresses degree-two vertices and parallel arcs. $N$ *displays* a network $N'$ if $N' = N|_Y$ for some $Y \subseteq X$. A network displays a collection if it displays each member. A **binet** is a network with two leaves. On $\{x, y\}$ there are exactly three binary level-1 binets: the tree type $T(x,y)$ and the reticulate types $R(x;y)$ and $R(y;x)$. In $R(x;y)$, the leaf $y$ lies below the reticulation. A collection of binets is *thin* if it has at most one binet per pair. For a thin collection $\mathcal B$ of binary level-1 binets, let $D_{\mathcal B}$ be the digraph on $X$ with an arc $(x,y)$ whenever $T(x,y) \in \mathcal B$ or $R(x;y) \in \mathcal B$. Call a bipartition $A|B$ of $X$ into nonempty parts a *typed split* if one of three conditions holds. Either no arc of $D_{\mathcal B}$ leaves $A$, or no arc leaves $B$, or for all $x \in A$ and $y \in B$ the arc $(x,y)$ is present iff $(y,x)$ is. For $A \subseteq X$, let $\mathcal B|_A = \{S \in \mathcal B : L(S) \subseteq A\}$ be the binets of $\mathcal B$ whose leaf set $L(S)$ lies in $A$.

**Theorem.** Let $\mathcal B$ be a thin collection of binary level-1 binets on $X$. Then $\mathcal B$ is displayed by a binary level-1 network iff $D_{\mathcal B}$ has a typed split $A|B$ with $\mathcal B|_A$ and $\mathcal B|_B$ both displayed by binary level-1 networks; this yields a polynomial-time algorithm in $|X|$.

## Expansion

Both sides are realized recursively by level-1 networks. They are joined either at a tree root, $T(N_A, N_B)$, or under a single reticulation, $R(N_A; N_B)$, and the result displays $\mathcal B$.

## Sources

- L. van Iersel, V. Moulton, E. de Swart, T. Wu, "Binets: fundamental building blocks for phylogenetic networks", Bulletin of Mathematical Biology 79(5) (2017) 1135–1154, Theorem 2 and Section 6, <https://doi.org/10.1007/s11538-017-0275-4>, PMCID PMC5488434.
