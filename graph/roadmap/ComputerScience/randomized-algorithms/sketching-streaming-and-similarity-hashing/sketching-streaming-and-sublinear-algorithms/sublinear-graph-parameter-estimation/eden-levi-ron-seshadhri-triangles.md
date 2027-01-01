# Eden–Levi–Ron–Seshadhri: approximately counting triangles in sublinear time

Eden, Levi, Ron and Seshadhri showed that, with degree, neighbour and pair queries, the number $t$ of triangles of a graph with $n$ vertices and $m$ edges can be $(1 \pm \varepsilon)$-approximated with $O^{\ast}(n/t^{1/3} + \min(m, m^{3/2}/t))$ queries, and that this number of queries is optimal up to polylogarithmic factors.

**Theorem (Eden–Levi–Ron–Seshadhri, 2017).** Let $G$ be a graph with $n$ vertices, $m$ edges and $t \ge 1$ triangles, accessible through degree queries (the degree of a vertex), neighbour queries (the $i$-th neighbour of a vertex) and pair queries (whether two vertices are adjacent). For every $\varepsilon \in (0, 1)$ there is a randomized algorithm that, with probability at least $2/3$, outputs $\hat t$ with $(1 - \varepsilon) t \le \hat t \le (1 + \varepsilon) t$, using an expected number of queries

$$
O\Bigl(\Bigl(\frac{n}{t^{1/3}} + \min\Bigl\{m, \frac{m^{3/2}}{t}\Bigr\}\Bigr) \cdot \mathrm{poly}\bigl(\log n, 1/\varepsilon\bigr)\Bigr),
$$

and expected running time $O\bigl(\bigl(\frac{n}{t^{1/3}} + \frac{m^{3/2}}{t}\bigr) \cdot \mathrm{poly}(\log n, 1/\varepsilon)\bigr)$, without prior knowledge of $m$ or $t$. (The cap $m$ applies to the queries only: reading all edges does not count triangles in time nearly linear in $m$.) Conversely, for every sufficiently small fixed $\varepsilon$, every algorithm with this guarantee needs $\Omega\bigl(\frac{n}{t^{1/3}} + \min\{m, \frac{m^{3/2}}{t}\}\bigr)$ queries for some graphs, so the bound on the queries is optimal up to factors polylogarithmic in $n$ and polynomial in $1/\varepsilon$.

## Expansion

Triangles are counted by assigning each to one of its vertices and estimating the sum of per-vertex counts by sampling vertices, then edges incident to them, then checking whether a random neighbour closes a triangle; heavy vertices, which participate in many triangles, are handled separately so that the variance of the estimator stays bounded. Unknown parameters are handled by geometric search over guesses of $t$ and $m$. The lower bounds come from reductions from communication-style hard instances with hidden dense structures.

Key unstated prerequisites needed before this node is ready for formalization:

- The general graph query model with degree, neighbour and pair queries.
- Variance reduction by separating heavy and light vertices and edges.
- Geometric search over unknown parameters and query lower bounds.

## Depends on

None.

## Proof depends on

- [Variance of the sample mean under pairwise independence](../../../../../Probability/laws-of-large-numbers/variance-sample-mean-of-pairwise.md)

## Sources

- T. Eden, A. Levi, D. Ron and C. Seshadhri, “Approximately Counting Triangles in Sublinear Time”, *SIAM Journal on Computing* 46(5) (2017), 1603–1646, [doi:10.1137/15m1054389](https://doi.org/10.1137/15m1054389) (main theorems).
