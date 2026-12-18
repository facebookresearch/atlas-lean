# de Caen Upper Bound on the First Zagreb Index

Every graph with $n\ge 2$ vertices and $m$ edges satisfies $M_1(G)\le m\left(\frac{2m}{n-1}+n-2\right)$, where $M_1(G)$ is the sum of squared degrees; the bound is attained by stars and complete graphs.

Let $G$ be a finite simple graph with $n\ge 2$ vertices, $m$ edges and vertex degrees $d_v$, and let $M_1(G)=\sum_v d_v^2$ be its first Zagreb index. Then

$$
M_1(G)\le m\left(\frac{2m}{n-1}+n-2\right).
$$

Equality holds, for example, for the star $K_{1,n-1}$, for the complete graph $K_n$, and for the edgeless graph.

## Context
Upper bounds on the first Zagreb index in terms of the numbers of atoms and bonds are basic tools in the extremal theory of degree-based molecular descriptors. De Caen's bound is sharp at both the sparse extreme (the star) and the dense extreme (the complete graph).

## Depends on
None.

## Proof depends on
None.

## Expansion
Since $M_1(G)=\sum_{uv\in E}(d_u+d_v)$ and the number of edges sharing no endpoint with a given edge $uv$ is $m+1-d_u-d_v$, the bound is equivalent to the statement that the number of ordered pairs of vertex-disjoint edges, $m(m+1)-M_1(G)$, is at least $m(n-3)(m-n+1)/(n-1)$. De Caen proves the inequality by a short elementary double-counting argument on the degree sequence, and the equality cases are checked directly: the star gives $n(n-1)$ on both sides and $K_n$ gives $n(n-1)^2$ on both sides. Prerequisites include the edge-sum form of $M_1$, the count of edges disjoint from a given edge, and the double-counting inequality from de Caen's argument, together with real division by $n-1$.

## Sources
- D. de Caen, An upper bound on the sum of squares of degrees in a graph, Discrete Mathematics 185 (1998) 245-248. [doi:10.1016/S0012-365X(97)00213-6](https://doi.org/10.1016/S0012-365X%2897%2900213-6)
