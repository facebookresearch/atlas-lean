# Plesnik Maximum Wiener Index of 2-Connected Graphs

Among all 2-connected graphs on $n\ge 3$ vertices, and more generally among all 2-edge-connected graphs on $n\ge 3$ vertices, the cycle $C_n$ is the unique graph of maximum Wiener index.

Let $G$ be a finite simple graph on $n\ge 3$ vertices, let $d(u,v)$ be its shortest-path distance, and let $W(G)=\sum_{\lbrace u,v\rbrace}d(u,v)$ be its Wiener index over unordered pairs of distinct vertices. Recall that $G$ is 2-connected if it is connected and has no cut vertex, and 2-edge-connected if it is connected and has no bridge; every 2-connected graph on at least $3$ vertices is 2-edge-connected. If $G$ is 2-edge-connected, then

$$
W(G)\le W(C_n)=\frac{n}{2}\left\lfloor\frac{n^2}{4}\right\rfloor ,
$$

with equality if and only if $G\cong C_n$. In particular the same holds for every 2-connected graph $G$ on $n$ vertices.

## Context
For cyclic molecular graphs, which contain no bridges when every atom lies on a ring, this theorem identifies the single large ring as the least compact structure in the sense of total distance. It complements the classical fact that the path maximizes the Wiener index among all connected graphs.

## Depends on
None.

## Proof depends on
None.

## Expansion
In $C_n$ each vertex has transmission $\sum_u d(u,v)=\lfloor n^2/4\rfloor$, which gives the value of $W(C_n)$. For a 2-connected graph, fix $v$ and consider its distance layers $N_i(v)$: every layer with $1\le i<\operatorname{ecc}(v)$ has at least two vertices, since a one-vertex layer would be a cut vertex, and maximizing $\sum_i i|N_i(v)|$ under this constraint gives transmission at most $\lfloor n^2/4\rfloor$, with equality only for layer sizes $2,2,\dots,2$ followed by $1$ or $2$; summing over $v$ bounds $W(G)$, and equality at every vertex forces $G$ to be connected and 2-regular, i.e. a cycle. For 2-edge-connected graphs the per-vertex estimate fails (in two $4$-cycles sharing one vertex, a vertex opposite the shared vertex has transmission $14>12=\lfloor 49/4\rfloor$), so Plesnik's global argument on distance sums is needed. Prerequisites include distance layers and eccentricity, the cut-vertex consequence of a one-vertex layer, a discrete optimization of layer profiles, the classification of connected 2-regular graphs as cycles, and Plesnik's global estimate for bridgeless graphs.

## Sources
- J. Plesnik, On the sum of all distances in a graph or digraph, Journal of Graph Theory 8 (1984) 1-21. [doi:10.1002/jgt.3190080102](https://doi.org/10.1002/jgt.3190080102)
