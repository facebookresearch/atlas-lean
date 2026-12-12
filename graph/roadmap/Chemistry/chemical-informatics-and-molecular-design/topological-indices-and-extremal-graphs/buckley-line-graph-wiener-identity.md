# Buckley Line-Graph Wiener Index Identity for Trees

For every tree $T$ on $n\ge 2$ vertices, the Wiener index of its line graph satisfies $W(L(T))=W(T)-n(n-1)/2$, so it is determined by the Wiener index of the tree itself.

Let $T$ be a finite tree with $n\ge 2$ vertices, so $T$ has $n-1\ge 1$ edges. Its line graph $L(T)$ has the edges of $T$ as vertices, two of them adjacent when they share an endpoint; $L(T)$ is connected. With $W$ denoting the Wiener index, the sum of shortest-path distances over unordered pairs of distinct vertices,

$$
W(L(T))=W(T)-\binom{n}{2}.
$$

## Context
The Wiener index of the line graph, also called the edge Wiener index, measures distances between bonds rather than atoms. For acyclic molecules this identity shows that it carries exactly the same information as the ordinary Wiener index.

## Depends on
None.

## Proof depends on
None.

## Expansion
For distinct edges $e=ab$ and $f=cd$ of $T$ with $b$ and $c$ the closest endpoints, at distance $k$, the four endpoint distances are $k$, $k+1$, $k+1$, $k+2$, and $d_{L(T)}(e,f)=k+1$; hence $d_{L(T)}(e,f)=\frac14\sum_{x\in e,\,y\in f}d_T(x,y)$. Summing over ordered pairs $(e,f)$ with $e\neq f$ counts each ordered vertex pair $(x,y)$ exactly $d_xd_y$ times, minus one when $xy$ is an edge, so $8\,W(L(T))=2\sum_{\lbrace x,y\rbrace}d_xd_y\,d(x,y)-2(n-1)$. The degree-product distance sum of a tree equals $4W(T)-(2n-1)(n-1)$, proved like the degree distance identity by summing over each vertex the parent-edge decomposition, and substituting gives $W(L(T))=W(T)-n(n-1)/2$. Prerequisites include the line graph of a simple graph and its distance in a tree, the endpoint-distance pattern for two edges of a tree, and the degree-product distance identity for trees.

## Sources
- A. A. Dobrynin, R. Entringer, I. Gutman, Wiener index of trees: theory and applications, Acta Applicandae Mathematicae 66 (2001) 211-249, Sect. 6 (presenting Buckley's line-graph identity). [doi:10.1023/A:1010767517079](https://doi.org/10.1023/A:1010767517079)
