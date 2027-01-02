# Young: Greedy-Dual for weighted caching with resource augmentation

Young showed that the Greedy-Dual algorithm for weighted caching, where pages have arbitrary fetch costs, with cache size $k$ is $k/(k - h + 1)$-competitive against an optimal offline algorithm with cache size $h \le k$, generalizing the Sleator–Tarjan bound for LRU.

**Theorem (Young, 1994).** In *weighted caching*, each page $p$ has a fetch cost $c(p) \ge 0$, requests arrive online, a requested page must be in the cache when served, and bringing $p$ into the cache costs $c(p)$. The Greedy-Dual algorithm with cache size $k \ge 1$ maintains a credit $H(p) \in [0, c(p)]$ for each cached page: on a request to a cached page $p$ it resets $H(p)$ to $c(p)$; on a request to an uncached page $p$ when the cache has a free slot, it loads $p$ with credit $c(p)$; when the cache is full, it decreases all credits by the minimum credit $\Delta$, evicts a page whose credit became $0$, and loads $p$ with credit $c(p)$. For every $h$ with $1 \le h \le k$ there is a constant $C$, independent of the request sequence (it may depend on $k$, $h$, the initial caches and the costs of the initially cached pages), such that for every finite request sequence $\sigma$

$$
\mathrm{cost}_{\mathrm{GD}}(\sigma) \le \frac{k}{k - h + 1} \, \mathrm{OPT}_h(\sigma) + C,
$$

where $\mathrm{OPT}_h(\sigma)$ is the optimal offline cost with cache size $h$. For $h = k$ this gives the ratio $k$, which is optimal for deterministic online algorithms: already for unit costs and $k + 1$ pages no deterministic online pager has ratio below $k$.

## Expansion

Young interprets Greedy-Dual as a primal-dual algorithm for the linear programming relaxation of offline weighted caching: the credits play the role of dual variables that are raised uniformly until some dual constraint becomes tight, which identifies the evicted page. Weak duality then bounds the algorithm's cost by $k/(k-h+1)$ times the value of a feasible dual solution of the size-$h$ offline relaxation, which is at most $\mathrm{OPT}_h$; the constant $C$ accounts for the initial credits and the initial cache contents. The optimality clause for $h = k$ is the deterministic lower bound for paging, which is the special case of unit costs. The resource-augmented bound $k/(k-h+1)$ for LRU of Sleator and Tarjan is the unit-cost special case with LRU tie breaking.

Key unstated prerequisites needed before this node is ready for formalization:

- Weighted caching as an online problem, with resource augmentation (online cache size $k$, offline cache size $h \le k$).
- The linear programming relaxation of offline weighted caching with cache size $h$, and weak duality.
- The dual-raising interpretation of the Greedy-Dual credits and the resulting bound on the dual objective.
- The deterministic lower bound $k$ for paging with $k + 1$ pages.

## Depends on

- [Paging as an online problem](../competitive-paging/paging-problem.md)
- [No deterministic online pager beats the ratio $k$](../competitive-paging/deterministic-lower-bound.md)

## Proof depends on

- [Paging as an online problem](../competitive-paging/paging-problem.md)
- [No deterministic online pager beats the ratio $k$](../competitive-paging/deterministic-lower-bound.md)
- [Weak duality for linear programs](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/weak-linear-programming-duality.md)

## Sources

- N. Young, “The k-server dual and loose competitiveness for paging”, *Algorithmica* 11(6) (1994), 525–541, [doi:10.1007/bf01189992](https://doi.org/10.1007/bf01189992) (main result as stated in the abstract: the $k/(k-h+1)$ bound for Greedy-Dual on weighted caching).
