# Graph-restricted game

Given a TU game and an undirected communication graph on its players, the graph-restricted game lets a coalition realize only what its communication-connected pieces achieve separately: the sum of the worths of the components it induces.

**Setting.** Let $(N,v)$ be a TU game with finite nonempty $N$ and $v(\emptyset)=0$. A communication graph is a set $g$ of unordered pairs $\{i,j\}$ of distinct players (links). For $S\subseteq N$, let $S/g$ be the partition of $S$ into the connected components of the graph with vertex set $S$ and link set $\{\{i,j\}\in g: i,j\in S\}$; two players of $S$ share a block exactly when a path of links of $g$ through players of $S$ joins them.

**Definition (Myerson 1977).** The graph-restricted game $v^g:2^N\to\mathbb{R}$ is

$$
v^g(S)=\sum_{T\in S/g}v(T),\qquad S\subseteq N,
$$

so that $v^g(\emptyset)=0$, the empty coalition having no components.

**Conventions.** Isolated players of $S$ form singleton components. If $g$ is the complete graph then $v^g=v$; if $g=\emptyset$ then $v^g(S)=\sum_{i\in S}v(\{i\})$. Always $v^g(S)=v(S)$ for $S$ connected in $g$, and $v^g\le v$ when $v$ is superadditive.

## Depends on

None.

## Proof depends on

None.

## Sources

- Myerson, R. B. (1977). Graphs and cooperation in games. Mathematics of Operations Research 2, 225-229. [doi:10.1287/moor.2.3.225](https://doi.org/10.1287/moor.2.3.225)
