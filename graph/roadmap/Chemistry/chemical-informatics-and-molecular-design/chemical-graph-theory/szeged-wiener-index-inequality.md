# Klavžar–Rajapakse–Gutman Szeged–Wiener theorem

For every connected graph the Szeged index is at least the Wiener index, and the two coincide exactly when every block of the graph is a complete graph; in particular they coincide on all trees.

Let $G=(V,E)$ be a finite connected simple graph with $n\ge1$ vertices and distance $d$. For an edge $e=uv$ put

$$n_u(e)=|\{w\in V: d(w,u)<d(w,v)\}|,\qquad n_v(e)=|\{w\in V: d(w,v)<d(w,u)\}|,$$

so vertices equidistant from $u$ and $v$ are counted in neither. The Szeged index is $Sz(G)=\sum_{uv\in E}n_u(e)n_v(e)$ and the Wiener index is $W(G)=\sum_{\{x,y\}}d(x,y)$ over unordered pairs of distinct vertices. Then

$$Sz(G)\ge W(G),$$

with equality if and only if every block of $G$ (every maximal connected subgraph without a cut vertex of its own, including bridges $K_2$) is a complete graph. For $n=1$ both sides are $0$.

## Context

Graduate chemical graph theory. The Szeged index was introduced as the cycle-aware analogue of Wiener's bond-by-bond formula; Dobrynin, Gutman and Dömötör studied it on bipartite graphs; the inequality $Sz\ge W$ and the block-graph equality case are proved in Klavžar, Rajapakse and Gutman. For trees with at least two vertices every block is $K_2$, so the theorem recovers Wiener's formula. The diamond $K_4-e$ already shows strictness: $W=7$ while $Sz=9$.

## Depends on

- [Szeged index](szeged-index.md)
- [Wiener index of an induced subgraph](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/spanning-trees-steiner-trees-and-network-design/wiener-connectors/minimum-wiener-connector-wiener-index.md)

## Proof depends on

- [Wiener index of an induced subgraph](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/spanning-trees-steiner-trees-and-network-design/wiener-connectors/minimum-wiener-connector-wiener-index.md)

## Proof sketch

Rewrite $Sz(G)=\sum_{\{x,y\}}N(x,y)$, where $N(x,y)$ is the number of edges $uv$ with $x$ strictly closer to $u$ and $y$ strictly closer to $v$ (or vice versa). Fix a geodesic $x=w_0,\dots,w_d=y$; for each of its $d=d(x,y)$ edges $w_{i}w_{i+1}$ we have $d(x,w_i)=i<i+1=d(x,w_{i+1})$ and symmetrically for $y$, so $N(x,y)\ge d(x,y)$ and $Sz\ge W$. If all blocks are complete, distances are additive along the block-cut tree and an edge $uv$ inside a block separates $x,y$ only if it lies on every geodesic between them, which gives $N=d$. Conversely, Klavžar, Rajapakse and Gutman show that a block $H$ of $G$ that is not complete contains vertices $x,y$ with $N(x,y)>d(x,y)$; since every block is an isometric subgraph of $G$, the inequality $Sz(G)\ge W(G)$ is then strict. For example, if $x z y$ is an induced path in $H$ and $x,y$ have a second common neighbour $z'$, then the four edges $xz$, $zy$, $xz'$, $z'y$ all separate $x$ from $y$, so $N(x,y)\ge4>2=d(x,y)$.

## Sources

- S. Klavžar, A. Rajapakse and I. Gutman, *The Szeged and the Wiener index of graphs*, Applied Mathematics Letters 9(5) (1996) 45–49. <https://doi.org/10.1016/0893-9659(96)00071-7>
- A. A. Dobrynin, I. Gutman and G. Dömötör, *A Wiener-type graph invariant for some bipartite graphs*, Applied Mathematics Letters 8 (1995) 57–62. <https://doi.org/10.1016/0893-9659(95)00067-z>
