# Degree Distance and Wiener Index Identity for Trees

For every tree $T$ on $n$ vertices, the degree distance $D'(T)$, the sum over vertex pairs of $(d_u+d_v)\,d(u,v)$, equals $4W(T)-n(n-1)$, where $W(T)$ is the Wiener index.

Let $T=(V,E)$ be a finite tree with $n\ge 1$ vertices, vertex degrees $d_v$ and shortest-path distance $d(u,v)$, and let $W(T)=\sum_{\lbrace u,v\rbrace}d(u,v)$ be its Wiener index, the sum over unordered pairs of distinct vertices. The degree distance is

$$
D'(T)=\sum_{\lbrace u,v\rbrace\subseteq V,\ u\neq v}\left(d_u+d_v\right)d(u,v).
$$

Then

$$
D'(T)=4W(T)-n(n-1).
$$

## Context
The degree distance is the non-trivial part of the Schultz molecular topological index, which equals $\sum_v d_v^2+D'(G)$. The identity shows that for acyclic molecules this index is determined by the Wiener index and the degree sequence, explaining the strong empirical correlation observed between the two descriptors.

## Depends on
None.

## Proof depends on
None.

## Expansion
Write $D(x)=\sum_{u}d(u,x)$ for the transmission of a vertex, so that $\sum_xD(x)=2W(T)$ and $D'(T)=\sum_u d_uD(u)=\sum_x\sum_u d_u\,d(u,x)$. For a fixed vertex $x$, regroup $\sum_u d_u\,d(u,x)$ as a sum over edges $uw$ of $d(u,x)+d(w,x)$; in a tree every edge has one endpoint $w$ farther from $x$ than the other, so the edge contributes $2d(w,x)-1$, and every vertex $w\neq x$ is the farther endpoint of exactly one edge, the first edge of its path toward $x$. Hence $\sum_u d_u\,d(u,x)=2D(x)-(n-1)$, and summing over $x$ gives $4W(T)-n(n-1)$. Prerequisites include the regrouping of a degree-weighted vertex sum as an edge sum, the parent-edge bijection in a tree rooted at $x$, and the fact that adjacent vertices of a tree have distances to $x$ differing by exactly one.

## Sources
- I. Gutman, Selected properties of the Schultz molecular topological index, Journal of Chemical Information and Computer Sciences 34 (1994) 1087-1089. [doi:10.1021/ci00021a009](https://doi.org/10.1021/ci00021a009)
- D. J. Klein, Z. Mihalic, D. Plavsic, N. Trinajstic, Molecular topological index: a relation with the Wiener index, Journal of Chemical Information and Computer Sciences 32 (1992) 304-305. [doi:10.1021/ci00008a008](https://doi.org/10.1021/ci00008a008)
