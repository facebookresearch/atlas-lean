# Computing the agreement distance is NP-hard

This page concerns the computational complexity of the agreement distance, a distance between two rooted binary phylogenetic networks on the same leaf set that is defined through maximum agreement graphs. It asks how hard it is to compute this distance for a given pair of networks.

**Setting.** Let $\mathcal{N}_n$ be the rooted binary phylogenetic networks on leaves $X = [n] = \{1,\dots,n\}$. These are rooted directed acyclic graphs whose vertices are the root $\rho$ (in-degree zero, out-degree one), leaves (in-degree one, out-degree zero) bijectively labelled by $X$, inner tree vertices (in-degree one, out-degree two) and reticulations (in-degree two, out-degree one). Following Bordewich, Linz and Semple (2017), networks may have parallel edges (two distinct edges joining the same pair of vertices).

**Maximum agreement graphs.** Let $G$ be a directed graph. The degree of a vertex is its number of incident edges. A *sprout* is an unlabelled vertex of degree one. $G$ has an *agreement embedding* into $N$ if some subdivision of each component of $G$ is a subgraph of $N$, with directions and labels preserved, such that the edges of $G$ map to pairwise edge-disjoint directed paths that together cover every edge of $N$, every labelled vertex of $N$ receives exactly one vertex of $G$ with its label, and at most two vertices of $G$ map to the same vertex of $N$, in which case one of them is a sprout and the other is a labelled isolated vertex, a vertex of in-degree two and out-degree zero, or a vertex of in-degree zero and out-degree two. Suppose $N'$ has $l \ge 0$ more reticulations than $N$ (otherwise exchange the roles of $N$ and $N'$). An *agreement graph* for $N, N'$ is a directed graph $G$ with components $S_1,\dots,S_k$ (agreement subgraphs) and single-edge components $E_1,\dots,E_l$ (disagreement edges) such that $G$ minus the $E_j$ has an agreement embedding into $N$ and $G$ has an agreement embedding into $N'$. A *maximum agreement graph* has the fewest sprouts. The **agreement distance** is

$$d_{\mathrm{AD}}(N, N') = s + l,$$

where $s$ is the number of sprouts in the agreement subgraphs of a maximum agreement graph.

**Theorem.** Given $N, N' \in \mathcal{N}_n$, computing $d_{\mathrm{AD}}$ is NP-hard.

## Sources

- Jonathan Klawitter, "The agreement distance of rooted phylogenetic networks", Discrete Mathematics & Theoretical Computer Science 21(3) (2019); arXiv:1806.05800, Corollary 4.3, <https://doi.org/10.48550/arXiv.1806.05800>. Published version: Discrete Mathematics & Theoretical Computer Science, Vol. 21 no. 3 , Graph Theory (May 23, 2019) dmtcs:4593, <https://doi.org/10.23638/DMTCS-21-3-19>.
