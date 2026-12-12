# Klein-Lukovits-Gutman Hyper-Wiener Path Identity

For a tree $T$, the hyper-Wiener index $WW(T)=\frac12\sum_{u<v}\left(d(u,v)^2+d(u,v)\right)$ equals the sum, over all paths of positive length in $T$, of the product of the numbers of vertices lying beyond the two ends of the path.

Let $T=(V,E)$ be a finite tree with $n\ge 1$ vertices and shortest-path distance $d$. For distinct vertices $u,v$ let $P(u,v)$ be the unique $u$-$v$ path and let

$$
n_u(v)=\left|\left\lbrace x\in V : u\ \text{lies on}\ P(x,v)\right\rbrace\right|,
$$

the number of vertices whose path to $v$ passes through $u$, counting $u$ itself. The hyper-Wiener index is

$$
WW(T)=\frac12\sum_{\lbrace u,v\rbrace\subseteq V,\ u\neq v}\left(d(u,v)^2+d(u,v)\right).
$$

Then

$$
WW(T)=\sum_{\lbrace u,v\rbrace\subseteq V,\ u\neq v}n_u(v)\,n_v(u).
$$

Restricting the right-hand sum to pairs at distance $1$ gives the edge formula $W(T)=\sum_{uv\in E}n_u(v)\,n_v(u)$ for the Wiener index.

## Context
Randic introduced the hyper-Wiener index for acyclic molecules through this path formula, and Klein, Lukovits and Gutman showed that it equals the distance expression above, which then serves as the definition for cycle-containing structures. The identity generalizes the classical edge-cut formula for the Wiener index of trees.

## Depends on
None.

## Proof depends on
None.

## Expansion
Count pairs consisting of an unordered vertex pair $\lbrace x,y\rbrace$ with $x\neq y$ and an unordered pair $\lbrace u,v\rbrace$ of distinct vertices with $P(u,v)\subseteq P(x,y)$. For fixed $\lbrace x,y\rbrace$ the subpaths of positive length of a path with $d(x,y)+1$ vertices number $\binom{d(x,y)+1}{2}=\frac12\left(d(x,y)^2+d(x,y)\right)$. For fixed $\lbrace u,v\rbrace$, the pairs $\lbrace x,y\rbrace$ whose path contains $P(u,v)$ correspond bijectively to choices of $x$ with $u$ on $P(x,v)$ and $y$ with $v$ on $P(y,u)$, because in a tree $P(x,y)$ is then the concatenation $P(x,u)P(u,v)P(v,y)$, and these two side sets are disjoint; this gives $n_u(v)\,n_v(u)$ pairs. Equating the two counts proves the identity. Prerequisites include unique paths in trees, the concatenation lemma for paths through a common subpath, the count of subpaths of a path, and a double-counting lemma for finite sets.

## Sources
- D. J. Klein, I. Lukovits, I. Gutman, On the definition of the hyper-Wiener index for cycle-containing structures, Journal of Chemical Information and Computer Sciences 35 (1995) 50-52. [doi:10.1021/ci00023a007](https://doi.org/10.1021/ci00023a007)
