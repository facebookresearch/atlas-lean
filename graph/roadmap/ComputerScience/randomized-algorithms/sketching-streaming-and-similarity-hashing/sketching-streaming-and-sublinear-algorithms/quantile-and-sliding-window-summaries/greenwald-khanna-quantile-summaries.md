# Greenwald–Khanna: space-efficient quantile summaries

Greenwald and Khanna gave a deterministic one-pass summary that, after reading $t$ elements, stores $O(\frac{1}{\varepsilon}\log(2 + \varepsilon t))$ elements and answers every rank query with additive error at most $\varepsilon t$.

**Theorem (Greenwald–Khanna, 2001).** Let elements of a totally ordered set arrive one at a time; ties are broken by arrival order, so that after $t \ge 1$ arrivals each element read so far has a well-defined rank in $\{1, \dots, t\}$. For every $\varepsilon \in (0, 1)$ there is a deterministic comparison-based streaming algorithm that, after each arrival, maintains a summary of

$$
O\Bigl(\frac{1}{\varepsilon} \log(2 + \varepsilon t)\Bigr)
$$

stored elements, each with two integer counters, such that for every $t \ge 1$ and every $r \in \{1, \dots, t\}$ it returns a stored element whose rank among the first $t$ arrivals lies in $[r - \varepsilon t,\ r + \varepsilon t]$. When $\varepsilon t < 1$ the summary simply stores all $t$ elements and answers exactly.

## Expansion

The summary is a sorted list of tuples $(v_i, g_i, \Delta_i)$, where $v_i$ is a stored element, $g_i = r_{\min}(v_i) - r_{\min}(v_{i-1})$ is the gap between the least possible ranks of consecutive stored elements and $\Delta_i = r_{\max}(v_i) - r_{\min}(v_i)$ bounds the uncertainty of the rank of $v_i$. While $\lfloor 2\varepsilon t\rfloor=0$, store the stream exactly. Thereafter the invariant $g_i + \Delta_i \le \lfloor 2 \varepsilon t \rfloor$ guarantees, provided the least and the greatest element are always stored with their exact ranks, that for every $r$ some tuple has $r - \varepsilon t \le r_{\min}(v_i)$ and $r_{\max}(v_i) \le r + \varepsilon t$. A new element is inserted with $g = 1$ and $\Delta = \lfloor 2\varepsilon t \rfloor - 1$ (or $\Delta = 0$ at the extremes or while $\lfloor 2\varepsilon t \rfloor = 0$), and periodically adjacent tuples are merged when the invariant permits. Grouping tuples into bands by the age of their $\Delta$ values, a counting argument shows that at most $O(1/\varepsilon)$ tuples per band survive, and there are $O(\log(2 + \varepsilon t))$ bands.

Key unstated prerequisites needed before this node is ready for formalization:

- Rank bounds $r_{\min}$, $r_{\max}$ of stored elements and their maintenance under insertions and merges.
- The query rule: the invariant $g_i + \Delta_i \le \lfloor 2\varepsilon t \rfloor$ implies an answer within $\varepsilon t$ for every rank.
- The banding argument bounding the number of tuples.

## Depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../frequency-moments-of-data-streams/streaming-algorithm.md)

## Proof depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../frequency-moments-of-data-streams/streaming-algorithm.md)

## Sources

- M. Greenwald and S. Khanna, “Space-efficient online computation of quantile summaries”, *Proceedings of the 2001 ACM SIGMOD International Conference on Management of Data* (2001), 58–66, [doi:10.1145/375663.375670](https://doi.org/10.1145/375663.375670) (main theorem).
