# The max connected $k$-set log-rank problem on graphs with a vertex of degree at most $C n^{1/\gamma}$

**The max connected $k$-set log-rank problem on graphs with a vertex of degree at most
$C n^{1/\gamma}$.** For reals $\gamma$ and $C$, this decision problem accepts a bitstring $x$
exactly when $x$ decodes to a well-formed max connected $k$-set log-rank instance
(`ConnectedKSetInstance`) whose interaction graph, on $n$ genes, has at least one vertex of degree
at most $C n^{1/\gamma}$ (`ConnectedKSetInstance.HasVertexOfDegreeLe`), and which has a set $S$ of
$k$ genes inducing a connected subgraph with score $w(S) \ge (-1)^s a / b$. It rejects every
other bitstring, those that decode to no instance included.

## Sources

- Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1, Theorem 2, on graphs with at least one node of degree $O(n^{1/c})$.
