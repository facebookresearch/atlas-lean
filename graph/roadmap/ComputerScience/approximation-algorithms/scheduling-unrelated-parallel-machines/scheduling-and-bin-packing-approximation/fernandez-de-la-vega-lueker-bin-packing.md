# Fernandez de la Vega–Lueker asymptotic approximation scheme for bin packing

Fernandez de la Vega and Lueker showed that for every $\varepsilon > 0$ bin packing can be solved in linear time within a factor $1 + \varepsilon$ of the optimum on all instances whose optimum is large enough, by discarding tiny items, grouping the remaining sizes linearly and solving a constant-size linear program.

**Theorem (Fernandez de la Vega and Lueker, 1981).** For a finite list $L = (s_1, \dots, s_n)$ of item sizes $s_i \in (0, 1]$, a *packing into $b$ bins* is a partition of $\{1, \dots, n\}$ into $b$ (possibly empty) classes each of total size at most $1$, and $L^{\ast}$ denotes the least $b$ for which a packing into $b$ bins exists. For every $\varepsilon > 0$ there exist an integer $N_{\varepsilon}$ and an algorithm $S_{\varepsilon}$ that, given $L$, outputs a packing of $L$ into $S_{\varepsilon}(L)$ bins using $O(n)$ arithmetic operations, comparisons and roundings to integers on the item sizes (the constant depending only on $\varepsilon$), such that

$$
S_{\varepsilon}(L) \le (1 + \varepsilon)\,L^{\ast} \quad \text{whenever } L^{\ast} \ge N_{\varepsilon} .
$$

Equivalently, up to replacing $\varepsilon$ by a constant multiple, $S_{\varepsilon}(L) \le (1+\varepsilon) L^{\ast} + C_{\varepsilon}$ for all $L$, with $C_{\varepsilon}$ depending only on $\varepsilon$.

## Expansion

Fix $\delta = \min(\varepsilon/4, 1/4)$. Items of size less than $\delta$ are set aside as small; let $n'$ be the number of large items, so $L^{\ast} \ge \delta n'$. If $n' = 0$, the grouping and linear-programming steps are skipped (so $h = 0$ is never used as a group size). Otherwise, with group size $h = \lceil \delta^{2} n' \rceil$, linear grouping cuts the large items, ordered by size with ties broken by index, into consecutive groups of $h$ items (the last possibly smaller). The algorithm does not sort: it finds the items of ranks $h, 2h, \dots$ by at most $\lceil 1/\delta^{2} \rceil$ calls to linear-time selection and then assigns every item to its group by comparing it with these boundary items, which takes $O(n)$ operations for fixed $\varepsilon$. Each item is rounded up to the largest size in its group and the group of largest items is packed one item per bin; comparing with the list rounded down shows that this costs at most $h \le \delta L^{\ast} + 1$ extra bins. The rounded instance has at most $\lceil 1/\delta^{2} \rceil$ distinct sizes, at most $1/\delta$ items fit in a bin, so the number of configurations (multisets of sizes fitting in a bin) is a constant; the configuration LP has at most $\lceil 1/\delta^{2} \rceil$ covering constraints, it is solved in constant time, and a basic optimal solution has at most that many nonzero coordinates, so rounding it up adds at most $\lceil 1/\delta^{2} \rceil$ bins. This packs the large items into at most $(1 + \delta) L^{\ast} + 1 + \lceil 1/\delta^{2} \rceil$ bins. Finally the small items are added by a forward-only scan, not by an unrestricted First Fit search: keep a pointer to a current bin, starting at the first bin; place each small item into the current bin if it fits, and otherwise advance the pointer to the next bin (opening a new empty bin beyond the last one) until it fits. A bin that the pointer leaves has load greater than $1 - \delta$, because a small item of size less than $\delta$ did not fit. The pointer moves at most once per bin, and each item is placed once, so the scan takes $O(n)$ operations; a literal First Fit search, which restarts from the first bin for every item, could take $\Theta(n^2)$ operations. If no new bin is opened, the bound above holds for the whole list. If a new bin is opened, every bin except the last has been left by the pointer and so has load greater than $1 - \delta$, so the number of bins is at most $L^{\ast}/(1 - \delta) + 1 \le (1 + 2\delta) L^{\ast} + 1$, using $\delta \le 1/2$. In both cases the number of bins is at most $(1 + 2\delta) L^{\ast} + 2 + \lceil 1/\delta^{2} \rceil \le (1 + \varepsilon) L^{\ast}$ once $L^{\ast} \ge N_{\varepsilon} = \lceil (2 + \lceil 1/\delta^{2} \rceil)/(2\delta) \rceil$, since $\varepsilon - 2\delta \ge 2\delta$.

Key unstated prerequisites needed before this node is ready for formalization:

- Linear-time selection and grouping by comparison with boundary items.
- Linear grouping lemma: rounding sizes up within groups of $h$ items increases the optimum by at most $h$.
- Configuration integer program for bin packing with boundedly many distinct sizes and its LP relaxation, with the support bound for basic solutions.
- Load bound for the forward-only scan with items of size less than $\delta$: every bin left by the pointer has load greater than $1 - \delta$.

## Depends on

None.

## Proof depends on

- [Basic feasible points are the extreme points](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/is-basic-pt-iff-mem-extreme-points.md)

## Sources

- W. Fernandez de la Vega and G. S. Lueker, "Bin packing can be solved within $1 + \varepsilon$ in linear time", Combinatorica 1(4) (1981), 349–355, [https://doi.org/10.1007/bf02579456](https://doi.org/10.1007/bf02579456) (main theorem: for every $\varepsilon > 0$ a linear-time algorithm with ratio at most $1 + \varepsilon$ once the optimum is sufficiently large, stated in Section 1 with the grouping construction and analysis in the following sections).
