# Incubator with branching factor $b$

For a real number $r$, let
$\beta = 26 \lceil r^2 / (r - 1) \rceil$, with the ceiling of a negative number read as $0$ and
$x/0$ read as $0$, so that $\beta = 0$ when $r \le 1$. Let $b$ be a function from the natural
numbers to the natural numbers, and $k \ge 1$ with $b(k) \ge 1$. A finite simple graph $G$ is an
incubator with branching factor $b$ and parameter $k$ when its vertex set is the disjoint union of
sets $V_1$, $V_2$, $V_3$ such that
1. $|V_1| = k \lceil r \sqrt{\beta}\, b(k) \rceil$, $|V_2| = k$ and $|V_3| = \beta k$;
2. $G[V_1, V_2]$ is biregular with $k \lceil r \sqrt{\beta}\, b(k) \rceil$ edges;
3. $G[V_2, V_3]$ is biregular with $\beta k\, b(k)^2$ edges;
4. $G[V_1]$, $G[V_2]$ and $G[V_1, V_3]$ have no edges;
5. $G[V_3]$ is a small-set expander of degree $\beta b(k)^2 - 1$ (`IsSmallSetExpanderOn`).
Here a bipartite graph $G[S, T]$ is biregular with $e$ edges when all vertices of $S$ have the same
number of neighbours in $T$, all vertices of $T$ the same number of neighbours in $S$, and $e$
edges join $S$ and $T$.

## Sources

- L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister, *Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019) 73–93, numbering of arXiv:1611.04209v4 (the version read), Definition 5, which defines the family for $r > 1$ and functions $b$ from the positive integers to the positive integers with $b(k) \le \sqrt{k}$.
