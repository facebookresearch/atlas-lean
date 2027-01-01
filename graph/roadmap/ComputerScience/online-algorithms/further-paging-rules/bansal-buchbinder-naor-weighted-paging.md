# Bansal–Buchbinder–Naor: $O(\log k)$-competitive randomized weighted paging

Bansal, Buchbinder and Naor gave an $O(\log k)$-competitive randomized online algorithm for weighted paging with cache size $k$ against an oblivious adversary, via a primal-dual fractional algorithm followed by an online rounding; this is optimal up to a constant factor.

**Theorem (Bansal–Buchbinder–Naor, 2012).** In *weighted paging* with cache size $k \ge 1$, each page $p$ of a universe has a weight $w(p) > 0$; requests to pages arrive online, a requested page must be in the cache (which holds at most $k$ pages) when the request is served, and in the **fetch-cost model** used here bringing page $p$ into the cache costs $w(p)$, evictions being free. The online algorithm and the offline optimum start from the same initial cache. There are an absolute constant $C$ and a randomized online algorithm such that, against an oblivious adversary (the request sequence $\sigma$ is fixed independently of the algorithm's random choices), for every finite request sequence $\sigma$,

$$
\mathbb{E}\bigl[\mathrm{cost}(\sigma)\bigr] \le C \log_2(k + 1) \cdot \mathrm{OPT}(\sigma) + b,
$$

where $\mathrm{OPT}(\sigma)$ is the optimal offline cost and $b$ does not depend on $\sigma$. The guarded factor $\log_2(k+1)$ is positive for $k = 1$; for $k = 1$ every miss is forced, so even a deterministic algorithm is optimal. The bound is optimal up to the constant $C$: for unit weights and a universe of at least $k + 1$ pages, no randomized online algorithm achieves a ratio below $H_k = \sum_{i=1}^k 1/i \ge \ln(k+1)$ against an oblivious adversary.

## Expansion

The fractional algorithm maintains, for each page $q$, the fraction $u_q \in [0,1]$ of $q$ missing from the cache, subject to the covering constraints of the paging linear program, which express that at any time at most $k$ pages are (fractionally) in the cache. On a request to $p$ it sets $u_p = 0$ and increases the missing fractions of the other pages continuously, using rates proportional to $(u_q+1/k)/w(q)$ for eligible pages with $u_q<1$ so that even a zero missing fraction can increase (which is why positive weights are assumed), until the covering constraint holds again; an associated dual solution of the paging covering linear program certifies that the fractional cost is $O(\log k)$ times the fractional optimum, as in the online primal-dual framework for covering problems. An online rounding scheme then maintains a probability distribution over integral caches whose marginals agree with the fractional solution, grouping pages into weight classes, at an expected cost $O(1)$ times the fractional cost. The optimality clause is the harmonic lower bound for unweighted paging.

Key unstated prerequisites needed before this node is ready for formalization:

- Weighted paging in the fetch-cost model, randomized online algorithms against an oblivious adversary, and the competitive ratio with an additive constant.
- The covering linear program for weighted paging and weak linear programming duality.
- The online primal-dual method with multiplicative updates for covering programs.
- The online rounding of fractional caching solutions to distributions over integral caches with $O(1)$ expected loss.

## Depends on

- [Paging as an online problem](../competitive-paging/paging-problem.md)
- [Randomized online strategies against an oblivious adversary](../competitive-analysis/randomized-online-strategies.md)
- [The randomized marking algorithm and the harmonic lower bound for paging](../competitive-paging/randomized-marking-algorithm-and-the-harmonic-lower-bound.md)

## Proof depends on

- [Paging as an online problem](../competitive-paging/paging-problem.md)
- [Randomized online strategies against an oblivious adversary](../competitive-analysis/randomized-online-strategies.md)
- [The randomized marking algorithm and the harmonic lower bound for paging](../competitive-paging/randomized-marking-algorithm-and-the-harmonic-lower-bound.md)
- [Weak duality for linear programs](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/weak-linear-programming-duality.md)

## Sources

- N. Bansal, N. Buchbinder and J. Naor, “A Primal-Dual Randomized Algorithm for Weighted Paging”, *Journal of the ACM* 59(4) (2012), 1–24, [doi:10.1145/2339123.2339126](https://doi.org/10.1145/2339123.2339126) (main result as stated in the abstract: an $O(\log k)$-competitive randomized algorithm for weighted paging, via a fractional primal-dual algorithm and online rounding).
