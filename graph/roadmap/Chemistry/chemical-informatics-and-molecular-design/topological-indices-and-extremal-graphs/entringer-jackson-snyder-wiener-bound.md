# Entringer-Jackson-Snyder Lower Bound on the Wiener Index

Every connected graph with $n$ vertices and $m$ edges has Wiener index at least $n(n-1)-m$, and the bound is attained exactly by the connected graphs of diameter at most $2$.

Let $G=(V,E)$ be a finite simple connected graph with $n=|V|\ge 1$ vertices and $m=|E|$ edges, and let $d(u,v)$ be the shortest-path distance between vertices $u,v\in V$. The Wiener index of $G$ is the sum of distances over unordered pairs of distinct vertices,

$$
W(G)=\sum_{\lbrace u,v\rbrace\subseteq V,\ u\neq v} d(u,v).
$$

Then

$$
W(G)\ge n(n-1)-m,
$$

and equality holds if and only if $\operatorname{diam}(G)\le 2$, that is, if and only if every two distinct non-adjacent vertices of $G$ have a common neighbor.

## Context
The Wiener index, introduced to correlate paraffin boiling points with molecular shape, is the oldest distance-based molecular descriptor. This bound shows that among connected molecular graphs with prescribed numbers of atoms and bonds, exactly the most compact ones, those of diameter at most two, minimize the total distance.

## Depends on
None.

## Proof depends on
None.

## Expansion
Exactly $m$ unordered pairs of distinct vertices are at distance $1$, namely the edges, and each of the remaining $\binom{n}{2}-m$ pairs is non-adjacent, hence at distance at least $2$ (finite because $G$ is connected). Therefore $W(G)\ge m+2\left(\binom{n}{2}-m\right)=n(n-1)-m$. Equality forces every non-adjacent pair to be at distance exactly $2$, which is the condition $\operatorname{diam}(G)\le 2$; conversely, if the diameter is at most $2$ every estimate above is tight. Prerequisites include the graph distance as a natural-number valued function on a connected finite graph, the lemma that the pairs at distance one are exactly the edges, and a splitting lemma for finite sums over adjacent and non-adjacent unordered pairs.

## Sources
- R. C. Entringer, D. E. Jackson, D. A. Snyder, Distance in graphs, Czechoslovak Mathematical Journal 26 (1976) 283-296. [doi:10.21136/CMJ.1976.101401](https://doi.org/10.21136/CMJ.1976.101401)
