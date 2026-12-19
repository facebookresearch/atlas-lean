# Chrobak–Larmore: double coverage is $k$-competitive on trees

Chrobak and Larmore proved that the double-coverage algorithm, which moves every server with a clear path to the request toward it at equal speed, is $k$-competitive for the $k$-server problem on every tree metric, matching the deterministic lower bound.

**Theorem (Chrobak–Larmore, 1991).** Let $T$ be a finite connected tree with positive edge lengths, viewed as a metric space whose points are the vertices and the points on edges, with $d$ the length of the unique path; $[x, y]$ denotes the closed path between points $x$ and $y$. There are $k \ge 1$ servers, indexed $1, \dots, k$, at points $s_1, \dots, s_k$ (several servers may share a point). The double-coverage algorithm serves a request at a point $r$ as follows. If some server is at $r$, nothing moves. Otherwise, at each moment call server $i$ *active* if (1) no server at a point different from $s_i$ lies on $[s_i, r]$, and (2) $i$ is the smallest index among the servers located at $s_i$. All active servers move toward $r$ along their paths at the same unit speed; the active set is recomputed whenever a moving server reaches a point occupied by another server or a point of another active server's path, and the move stops as soon as some server reaches $r$. The active set is nonempty (a server nearest to $r$ with smallest index among those at its point is active) and only shrinks during the service of a request, so each request is served after finitely many such phases. For every request sequence $\sigma$ and every initial configuration,

$$
\mathrm{cost}_{\mathrm{DC}}(\sigma) \le k \cdot \mathrm{OPT}(\sigma) + \Phi_0,
$$

where $\mathrm{OPT}(\sigma)$ is the optimal offline cost from the same initial configuration and $\Phi_0 = \sum_{i \lt j} d(s_i, s_j)$ is computed from the initial positions. If $T$ has at least one edge, it has more than $k$ points, so no deterministic online algorithm has a ratio below $k$ on $T$, and double coverage is optimal; a tree with a single vertex is trivial.

## Expansion

Use the potential $\Phi = k\,M + \Sigma$, where $M$ is the minimum-cost matching distance between the algorithm's servers and the offline servers, and $\Sigma = \sum_{i \lt j} d(s_i, s_j)$. For each request, let the offline algorithm move first. If it moves a server by $\delta$, then $M$ grows by at most $\delta$ and $\Sigma$ is unchanged, so $\Phi$ grows by at most $k\delta$. Now some offline server is at $r$. Consider a phase in which the active set $A$ is constant, with $q = |A| \ge 1$, and every active server moves by $\delta$; the algorithm pays $q\delta$.

Matching term. In some minimum matching the offline server at $r$ is matched to an active server: if it is matched to an inactive server $s$, the active server $a$ lying on $[s, r]$ (there is exactly one, see below) can swap partners with $s$, because $d(a, r) + d(s, x) \le d(a, r) + d(s, a) + d(a, x) = d(s, r) + d(a, x)$ for $a \in [s, r]$. That active server approaches its partner by $\delta$, and each of the other $q - 1$ active servers moves away from its partner by at most $\delta$, so $M$ changes by at most $(q - 2)\delta$.

Pairwise term. Two active servers lie on neither's path to $r$, so during the phase both move toward the point where their paths to $r$ meet, and their distance decreases by $2\delta$; this contributes $-q(q-1)\delta$. For an inactive server $s$, exactly one active server lies on $[s, r]$ (the one on that path nearest to $r$ with smallest index; two active servers on one path would block each other), and it moves away from $s$ by $\delta$, while each of the other $q - 1$ active servers moves toward the meeting point of its path with $[s, r]$ and approaches $s$ by $\delta$; this contributes $-(q - 2)\delta$ per inactive server. A phase ends before any of these geometric relations changes.

Altogether $\Delta\Phi \le k(q-2)\delta - q(q-1)\delta - (k - q)(q-2)\delta = -q\delta$, which pays for the algorithm's movement. Summing, $\mathrm{cost}_{\mathrm{DC}} + \Phi_{\mathrm{end}} \le k\,\mathrm{OPT} + \Phi_0$ with $M = 0$ initially, and $\Phi_{\mathrm{end}} \ge 0$.

Key unstated prerequisites needed before this node is ready for formalization:

- The $k$-server problem on a metric space, with configurations as multisets of points and the offline optimum from a common initial configuration.
- The matching distance between configurations and its triangle inequality.
- Potential functions certifying competitiveness: if every step satisfies $\mathrm{cost}_{\mathrm{on}} + \Delta\Phi \le k\,\mathrm{cost}_{\mathrm{off}}$ with $\Phi \ge 0$, then the online cost is at most $k$ times the offline cost plus the initial potential.
- Path geometry in trees: for points $s$, $a$, $r$ with $a \in [s, r]$, $d(s, r) = d(s, a) + d(a, r)$, and two paths to a common point meet and then coincide.
- The deterministic lower bound $k$ on every metric space with at least $k + 1$ points.

## Depends on

- [The k-server problem](../paging-and-k-server/the-k-server-problem.md)
- [No deterministic k-server algorithm beats ratio k](deterministic-k-server-lower-bound.md)

## Proof depends on

- [The k-server problem](../paging-and-k-server/the-k-server-problem.md)
- [No deterministic k-server algorithm beats ratio k](deterministic-k-server-lower-bound.md)
- [Matching distance between server configurations](matching-distance-between-configurations.md)
- [Potential functions certify competitiveness](../competitive-analysis/potential-functions-certify-competitiveness.md)

## Sources

- M. Chrobak and L. L. Larmore, “An Optimal On-Line Algorithm for K Servers on Trees”, *SIAM Journal on Computing* 20(1) (1991), 144–148, [doi:10.1137/0220008](https://doi.org/10.1137/0220008) (main result as stated in the abstract: double coverage is $k$-competitive on trees; the tie rules and the phase-by-phase potential computation are written out in the Expansion).
