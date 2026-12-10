# PR distance at most thrice agreement distance

This page relates the prune and regraft (PR) distance of two rooted binary phylogenetic networks on the same leaf set to their agreement distance, which is defined through maximum agreement graphs. It asks how large the PR distance can be in terms of the agreement distance.

**Setting.** Let $\mathcal{N}_n$ be the rooted binary phylogenetic networks on leaves $X = [n] = \{1,\dots,n\}$. These are rooted directed acyclic graphs whose vertices are the root $\rho$ (in-degree zero, out-degree one), leaves (in-degree one, out-degree zero) bijectively labelled by $X$, inner tree vertices (in-degree one, out-degree two) and reticulations (in-degree two, out-degree one). The tree vertices are the inner tree vertices, the leaves and the root. Following Bordewich, Linz and Semple (2017), networks may have parallel edges (two distinct edges joining the same pair of vertices).

**Prune and regraft.** A reticulation edge is an edge whose head is a reticulation. A **prune and regraft (PR)** operation on an edge $e = (u,v)$ is one of three kinds. PR$^0$ prunes $e$ at its tail (if $u$ is a tree vertex) or at its head (if $v$ is a reticulation) and regrafts it to a subdivision of another admissible edge. PR$^+$ adds a new reticulation edge. PR$^-$ deletes a reticulation edge $(u,v)$ with $u$ a tree vertex and $v$ a reticulation. The **PR distance** $d_{\mathrm{PR}}(N,N')$ is the length of a shortest sequence $N = N_0, N_1, \dots, N_k = N'$ of networks in $\mathcal{N}_n$ in which each $N_i$ is obtained from $N_{i-1}$ by one PR operation.

**Maximum agreement graphs.** Let $G$ be a directed graph. The degree of a vertex is its number of incident edges. A *sprout* is an unlabelled vertex of degree one. $G$ has an *agreement embedding* into $N$ if some subdivision of each component of $G$ is a subgraph of $N$, with directions and labels preserved, such that the edges of $G$ map to pairwise edge-disjoint directed paths that together cover every edge of $N$, every labelled vertex of $N$ receives exactly one vertex of $G$ with its label, and at most two vertices of $G$ map to the same vertex of $N$, in which case one of them is a sprout and the other is a labelled isolated vertex, a vertex of in-degree two and out-degree zero, or a vertex of in-degree zero and out-degree two. Suppose $N'$ has $l \ge 0$ more reticulations than $N$ (otherwise exchange the roles of $N$ and $N'$). An *agreement graph* for $N, N'$ is a directed graph $G$ with components $S_1,\dots,S_k$ (agreement subgraphs) and single-edge components $E_1,\dots,E_l$ (disagreement edges) such that $G$ minus the $E_j$ has an agreement embedding into $N$ and $G$ has an agreement embedding into $N'$. A *maximum agreement graph* has the fewest sprouts. The **agreement distance** is

$$d_{\mathrm{AD}}(N, N') = s + l,$$

where $s$ is the number of sprouts in the agreement subgraphs of a maximum agreement graph.

**Theorem.** For all $N, N' \in \mathcal{N}_n$, $d_{\mathrm{PR}}(N,N') \le 3\,d_{\mathrm{AD}}(N,N')$.

## Expansion

In an agreement embedding, a sprout attaches to an edge when it is mapped to an inner vertex of the path of that edge. Given a maximum agreement graph, one can choose an embedding into $N'$ in which no sprout attaches to a disagreement edge and disagreement edges attach in order. Reattaching the components one at a time then costs at most three PR operations per sprout or disagreement edge, because regrafting in a network may first require temporarily moving a neighbouring edge to avoid creating cycles or parallel edges.

## Sources

- Jonathan Klawitter, "The agreement distance of rooted phylogenetic networks", Discrete Mathematics & Theoretical Computer Science 21(3) (2019); arXiv:1806.05800, Theorem 5.3, <https://doi.org/10.48550/arXiv.1806.05800>. Published version: Discrete Mathematics & Theoretical Computer Science, Vol. 21 no. 3 , Graph Theory (May 23, 2019) dmtcs:4593, <https://doi.org/10.23638/DMTCS-21-3-19>.
