# LP rounding for consistent filtering is a 3-approximation

Let $G = (V, E)$ be a finite graph, and let $d$ and $r$ be real-valued functions on the unordered pairs of vertices, the length and the reward, with $r(e) \ge 0$ for every pair $e$. A [violated triangle](../../../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/is-violated-triangle.md) is a set of three pairwise adjacent vertices $u, v, w$ with $d(\{u,w\}) + d(\{w,v\}) < d(\{u,v\})$ for some naming of the three. Let $\bar\Delta$ be the set of violated triangles. For an unordered pair $e$ of vertices, let $S_e \subseteq \bar\Delta$ be the set of violated triangles that contain two distinct vertices forming $e$, with weight $r(e)$. These form the [set-cover instance of ConsT](../../cons-tcover.md). A set $F$ of unordered pairs is a *cover* if every violated triangle lies in some $S_e$ with $e \in F$.

A [fractional cover](../../../../../../ComputerScience/approximation-algorithms/lp-based-approximation/fractional-cover.md) is a family $x = (x_e)$ of real numbers, indexed by the unordered pairs of vertices, with $x_e \ge 0$ for every $e$ and $\sum_{e : t \in S_e} x_e \ge 1$ for every $t \in \bar\Delta$. Let $x$ be an optimal one: $\sum_e r(e) x_e \le \sum_e r(e) y_e$ for every fractional cover $y$. Let $I$ be the set of pairs $e$ with $3 x_e \ge 1$.

**Theorem.** Under these assumptions:

- $I$ is a cover;
- $E \setminus I$ is a [$2$-consistent edge set](../../../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/is-consistent-edge-set.md) of $G$;
- $\sum_{e \in I} r(e) \le 3 \sum_{e \in F} r(e)$ for every cover $F$;
- $\sum_{e \in I} r(e)$ is at most $3$ times the infimum of $\sum_{e \in F} r(e)$ over all covers $F$.

So solving the linear program and removing the edges with $x_e \ge 1/3$ leaves a consistent graph and removes at most $3$ times the reward removed by an [optimal filtering](optimal-filterings-are-minimum-weight-covers.md). The factor is $3$ because every violated triangle lies in exactly three of the sets $S_e$, one for each of its edges.

## Sources

- G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller, C. Kingsford, "Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for Molecular Biology 8:8 (2013), the set-cover algorithm, <https://doi.org/10.1186/1748-7188-8-8>, PMCID PMC3655033.
