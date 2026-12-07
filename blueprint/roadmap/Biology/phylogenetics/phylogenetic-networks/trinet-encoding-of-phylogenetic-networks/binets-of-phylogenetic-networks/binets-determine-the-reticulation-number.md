# Binets determine the reticulation number

This page asks what the binets displayed by a binary level-1 network reveal about the network. It looks at one parameter: the number of reticulation vertices.

**Setting.** A phylogenetic network $N$ on a finite set $X$ is a rooted acyclic digraph with leaves bijectively labelled by $X$ and no vertex of in- and out-degree $1$. An interior vertex is a *tree vertex* if it has in-degree $1$, and a *reticulation vertex* if its in-degree is greater than $1$. $N$ is *binary* if the root and tree vertices have out-degree $2$ and reticulations have in-degree $2$ and out-degree $1$. It is *level-1* if each biconnected component contains at most one reticulation. A *stable ancestor* of $U \subseteq V(N)$ is a vertex outside $U$ lying on every root-to-$U$ path. The lowest one is $\mathrm{LSA}(U)$. The *subnet* $N|_Y$ keeps the vertices on paths from $\mathrm{LSA}(Y)$ to $Y$, and suppresses degree-two vertices and parallel arcs. A **binet** is a network with two leaves, and $\mathcal B(N) = \{N|_Y : |Y| = 2\}$. Two networks $N_1, N_2$ on $X$ are *isomorphic* if a bijection $f$ from the vertices of $N_1$ to those of $N_2$ fixes every leaf in $X$, and $(u,v)$ is an arc of $N_1$ iff $(f(u), f(v))$ is an arc of $N_2$.

**Theorem.** If two binary level-1 networks $N_1, N_2$ on $X$ satisfy $\mathcal B(N_1) = \mathcal B(N_2)$, then they have the same number of reticulation vertices, even though they need not be isomorphic.

## Expansion

The proof first reduces to level-1 networks whose cycles have length three. It then argues by induction on $|X|$ that each reticulation leaves a reticulate-binet signature that cannot be produced with a different number of reticulations. Binets do not determine the network: two non-isomorphic trinets can display the same three binets.

## Sources

- L. van Iersel, V. Moulton, E. de Swart, T. Wu, "Binets: fundamental building blocks for phylogenetic networks", Bulletin of Mathematical Biology 79(5) (2017) 1135–1154, Theorem 4, <https://doi.org/10.1007/s11538-017-0275-4>, PMCID PMC5488434.
