# LRU is $(k, k)$-competitive in the framework

Let $k \ge 1$ and let $c_0$ be a legal cache
(a list of distinct pages, at most $k$ of them). In paging with capacity $k$ from $c_0$, the LRU
strategy from $c_0$ is feasible, and on every request sequence $\sigma$ its cost is at most
$k \cdot \mathrm{OPT}(\sigma) + k$, where $\mathrm{OPT}(\sigma)$ is the offline optimum.
