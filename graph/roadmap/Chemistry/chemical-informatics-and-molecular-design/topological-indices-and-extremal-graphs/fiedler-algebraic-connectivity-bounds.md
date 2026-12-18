# Fiedler Bounds on Algebraic Connectivity

The algebraic connectivity of a connected graph on $n\ge 2$ vertices is at least $2(1-\cos(\pi/n))$, the value for the path, and for non-complete graphs it is at most the vertex connectivity, which is at most the minimum degree.

Let $G$ be a finite simple connected graph on $n\ge 2$ vertices with Laplacian $L=D-A$ and Laplacian eigenvalues $0=\lambda_1\le\lambda_2\le\dots\le\lambda_n$. The algebraic connectivity is $a(G)=\lambda_2$. Let $\kappa(G)$ be the vertex connectivity, the least number of vertices whose deletion leaves a disconnected graph or a single vertex, and let $\delta(G)$ be the minimum degree. Then

$$
a(G)\ge 2\left(1-\cos\frac{\pi}{n}\right)=a(P_n),
$$

where $P_n$ is the path on $n$ vertices, and if $G$ is not complete then

$$
a(G)\le\kappa(G)\le\delta(G).
$$

## Context
Algebraic connectivity quantifies how well connected a molecular or network graph is and governs diffusion and synchronization rates on it. Fiedler's bounds pin it between the value of the linear chain and the combinatorial connectivity of the graph.

## Depends on
None.

## Proof depends on
None.

## Expansion
By the Courant-Fischer characterization $a(G)=\min\left\lbrace x^{\top}Lx/x^{\top}x : x\perp\mathbf{1},\ x\neq 0\right\rbrace$, adding edges cannot decrease $a$, so $a(G)\ge a(T)$ for a spanning tree $T$, and the path minimizes algebraic connectivity among trees on $n$ vertices; the explicit Laplacian spectrum $2-2\cos(k\pi/n)$, $k=0,\dots,n-1$, of $P_n$ gives the value $2(1-\cos(\pi/n))$. For the upper bound, interlacing under vertex deletion gives $a(G)\le a(G-v)+1$, so $a(G)\le a(G-S)+|S|$ for any vertex set $S$, and choosing a separating set $S$ of size $\kappa(G)$ (which exists because $G$ is not complete) makes $a(G-S)=0$. Finally $\kappa(G)\le\delta(G)$ because deleting the neighborhood of a vertex of minimum degree separates it from some remaining vertex when $G$ is not complete. Prerequisites include Courant-Fischer for symmetric matrices, the path Laplacian spectrum, the comparison of trees with the path, the vertex-deletion interlacing inequality, and Whitney's inequality.

## Sources
- M. Fiedler, Algebraic connectivity of graphs, Czechoslovak Mathematical Journal 23 (1973) 298-305. [doi:10.21136/CMJ.1973.101168](https://doi.org/10.21136/CMJ.1973.101168)
