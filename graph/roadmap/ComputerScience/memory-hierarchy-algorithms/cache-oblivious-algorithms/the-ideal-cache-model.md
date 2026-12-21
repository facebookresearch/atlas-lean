# The ideal-cache model

Let $Z$ and $L$ be natural numbers with $0 < L \le Z$. The $(Z, L)$ ideal cache has a budget of $Z$ words and lines of $L$ consecutive words: word addresses are natural numbers, so main memory has no size bound, and the word at address $a$ lies in the line $\lfloor a/L \rfloor$. The cache is fully associative, holds at most $\lfloor Z/L \rfloor$ lines (at least one, as $L \le Z$) and starts empty. It serves a finite sequence of word accesses $a_1, \dots, a_m$ as the line requests $\lfloor a_1/L \rfloor, \dots, \lfloor a_m/L \rfloor$, in this order. A request for a line in the cache is a *hit*, and the cache does not change. Otherwise it is a *miss*, and the line is brought into the cache: if the cache holds fewer than $\lfloor Z/L \rfloor$ lines, no line leaves it; otherwise the resident line whose next request comes furthest in the future is evicted, where a line never requested again counts as infinitely far and, among several such lines, the one brought in most recently is evicted. The *miss count* $Q(a_1, \dots, a_m; Z, L)$ of the access sequence is its number of misses.

## Remarks

By [Cache Misses le](cache-misses-le.md), no legal way of serving the same line requests from an empty cache with room for $\lfloor Z/L \rfloor$ lines has fewer misses, which is why the source calls this replacement strategy optimal.

An algorithm's [work and cache complexity](execution-costs.md) are measured on its [RAM access trace](ram-trace.md). The distinction between [cache-aware and cache-oblivious algorithms](cache-algorithm.md) concerns how the program is chosen, whereas the [tall-cache assumption](tall-cache.md) concerns how $Z$ grows relative to $L$.

## Sources

- M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, "Cache-oblivious algorithms", *Proceedings of the 40th IEEE FOCS*, 1999, Section 1 and Figure 1
