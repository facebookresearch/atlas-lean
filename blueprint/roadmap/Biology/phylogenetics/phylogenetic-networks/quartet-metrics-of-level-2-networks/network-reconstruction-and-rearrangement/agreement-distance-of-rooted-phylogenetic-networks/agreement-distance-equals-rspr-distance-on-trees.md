# Agreement distance equals rSPR distance on trees

This page compares the agreement distance, defined for rooted binary phylogenetic networks through maximum agreement graphs, with the classical rooted subtree prune and regraft (rSPR) distance in the case where both inputs are rooted binary phylogenetic trees.

**Setting.** Let $\mathcal{N}_n$ be the rooted binary phylogenetic networks on leaves $X = [n] = \{1,\dots,n\}$. These are rooted directed acyclic graphs whose vertices are the root $\rho$ (in-degree zero, out-degree one), leaves (in-degree one, out-degree zero) bijectively labelled by $X$, inner tree vertices (in-degree one, out-degree two) and reticulations (in-degree two, out-degree one). Let $\mathcal{T}_n \subset \mathcal{N}_n$ be the trees, that is, the networks without reticulations. Following Bordewich, Linz and Semple (2017), networks may have parallel edges (two distinct edges joining the same pair of vertices). The **rooted subtree prune and regraft (rSPR)** operation prunes a subtree of a tree in $\mathcal{T}_n$ and regrafts it to an edge of the remaining tree. The **rSPR distance** $d_{\mathrm{rSPR}}(T,T')$ is the minimal number of rSPR operations needed to transform $T$ into $T'$.

**Maximum agreement graphs.** Let $G$ be a directed graph. The degree of a vertex is its number of incident edges. A *sprout* is an unlabelled vertex of degree one. $G$ has an *agreement embedding* into $N$ if some subdivision of each component of $G$ is a subgraph of $N$, with directions and labels preserved, such that the edges of $G$ map to pairwise edge-disjoint directed paths that together cover every edge of $N$, every labelled vertex of $N$ receives exactly one vertex of $G$ with its label, and at most two vertices of $G$ map to the same vertex of $N$, in which case one of them is a sprout and the other is a labelled isolated vertex, a vertex of in-degree two and out-degree zero, or a vertex of in-degree zero and out-degree two. Suppose $N'$ has $l \ge 0$ more reticulations than $N$ (otherwise exchange the roles of $N$ and $N'$). An *agreement graph* for $N, N'$ is a directed graph $G$ with components $S_1,\dots,S_k$ (agreement subgraphs) and single-edge components $E_1,\dots,E_l$ (disagreement edges) such that $G$ minus the $E_j$ has an agreement embedding into $N$ and $G$ has an agreement embedding into $N'$. A *maximum agreement graph* has the fewest sprouts. The **agreement distance** is

$$d_{\mathrm{AD}}(N, N') = s + l,$$

where $s$ is the number of sprouts in the agreement subgraphs of a maximum agreement graph.

**Proposition.** On $\mathcal{T}_n$, $d_{\mathrm{AD}}$ equals the rSPR distance: $d_{\mathrm{AD}}(T,T') = d_{\mathrm{rSPR}}(T,T')$ for all $T, T' \in \mathcal{T}_n$.

## Expansion

An agreement forest for two trees is an agreement graph whose agreement subgraphs are phylogenetic trees with unlabelled roots, except one, which is a phylogenetic tree with root $\rho$ or the isolated vertex $\rho$. A maximum agreement graph of two trees need not be an agreement forest, since it may contain sprouts that are heads of their edges. The proof converts it into a maximum agreement forest with no more sprouts.

## Sources

- Jonathan Klawitter, "The agreement distance of rooted phylogenetic networks", Discrete Mathematics & Theoretical Computer Science 21(3) (2019); arXiv:1806.05800, Proposition 4.2, <https://doi.org/10.48550/arXiv.1806.05800>. Published version: Discrete Mathematics & Theoretical Computer Science, Vol. 21 no. 3 , Graph Theory (May 23, 2019) dmtcs:4593, <https://doi.org/10.23638/DMTCS-21-3-19>.
