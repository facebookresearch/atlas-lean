# Single-pass graph streaming space complexity of $s$-$t$ connectivity

Deciding $s$-$t$ connectivity of an $n$-vertex graph in a single insertion-only edge stream requires $\Omega(n)$ bits of space (via Indexing), whereas the semi-streaming spanning-forest algorithm solves connectivity and bipartiteness in $O(n \log n)$ bits.

## Statement

Let $n \ge 4$ be an integer and consider insertion-only streams of undirected edges on vertex set $V = \{1, \dots, n\}$.

1. *Upper bound (semi-streaming)*: Maintaining a maximal spanning forest $F$ (inserting each edge $(u, v)$ if $u$ and $v$ lie in different components of $F$) uses at most $n - 1$ edges, i.e. $O(n \log n)$ bits of space, and decides $s$-$t$ connectivity and global connectivity exactly; maintaining a $2$-coloring of each tree component of $F$ and checking whether any cycle-closing edge joins same-colored vertices also decides bipartiteness in $O(n \log n)$ bits.

2. *Lower bound*: For every error bound $0 \le \varepsilon < 1/2$, any single-pass randomized streaming algorithm deciding $s$-$t$ connectivity on $n$-vertex graphs with error at most $\varepsilon$ requires $\Omega(n)$ bits of space.

## Proof

For the upper bound, any edge closing a cycle in $F$ leaves connected components unchanged, so $F$ has the exact same connected components as the full graph and has at most $n - 1$ edges; moreover, a graph is bipartite iff no non-tree edge connects two vertices of the same parity in a spanning forest $2$-coloring. For the lower bound, reduce from $\mathrm{INDEX}_k$ with $k = \lfloor (n - 2)/2 \rfloor$: given $x \in \{0,1\}^k$, Alice creates vertices $u_1, \dots, u_k$ and $v_1, \dots, v_k$ and inserts edge $(u_j, v_j)$ iff $x_j = 1$, sending the streaming memory state to Bob. Given index $i \in \{1, \dots, k\}$, Bob inserts edges $(s, u_i)$ and $(v_i, t)$. Then $s$ and $t$ are connected if and only if $x_i = 1$. Thus the streaming space $S$ satisfies

$$
S \ge R_{\varepsilon}^{\to}(\mathrm{INDEX}_k) \ge (1 - H_2(\varepsilon)) k = \Omega(n).
$$

## Depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/streaming-algorithm.md)

## Proof depends on

- [One-way randomized lower bound for the Indexing problem](index-problem-one-way-lower-bound.md)
- [Randomized streaming algorithm with $s$ bits of memory](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/streaming-algorithm.md)

## Sources

- M. R. Henzinger, P. Raghavan, and S. Rajagopalan, "Computing on data streams", *External Memory Algorithms*, DIMACS Series 50, pp. 107–118, 1999, [https://doi.org/10.1090/dimacs/050/05](https://doi.org/10.1090/dimacs/050/05).
- J. Feigenbaum, S. Kannan, A. McGregor, S. Suri, and J. Zhang, "On graph problems in a semi-streaming model", *Theoretical Computer Science* 348(2–3):207–216, 2005, Section 2, [https://doi.org/10.1016/j.tcs.2005.09.013](https://doi.org/10.1016/j.tcs.2005.09.013).
