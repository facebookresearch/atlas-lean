# Expected cache misses of randomized work stealing

Under randomized work stealing, a nested-parallel computation incurs in expectation at most $O(\lceil m/s \rceil C P T_\infty)$ cache misses beyond its sequential execution.

Consider a race-free *nested-parallel computation* (represented by a series-parallel DAG of work $T_1$ and critical-path span $T_\infty$) executed on a hardware-controlled shared-memory machine with $P \ge 1$ processors, each equipped with a private simple cache (such as LRU or direct-mapped) of $C \ge 1$ blocks, assuming no false sharing. Let $M_1(C)$ be the number of cache misses incurred by the sequential depth-first execution on one processor, and let $M_P(C)$ be the total number of cache misses incurred across all $P$ processors by the randomized work-stealing scheduler.

**Theorem (Acar, Blelloch and Blumofe, Section 6, Lemma 16 and Theorem 17).** Under randomized work stealing where a cache miss takes time $m \ge 1$ and a steal takes time $s \ge 1$, the expected number of steals satisfies $\mathbb{E}[\tau] = O(\lceil m / s \rceil P T_\infty)$, yielding expected total cache misses

$$
\mathbb{E}[M_P(C)] \le M_1(C) + O\!\left(\left\lceil \frac{m}{s} \right\rceil C P T_\infty\right).
$$

## Proof sketch

Lemma 16 bounds the expected number of steals by $O(\lceil m/s \rceil P T_\infty)$, and the [steal-drift bound](cache-complexity-of-randomized-work-stealing.md) $M_P(C) \le M_1(C) + 2 C \tau$ then gives the expected bound by linearity of expectation.

## Depends on

- [Cache-miss upper bound for work stealing on nested-parallel computations](cache-complexity-of-randomized-work-stealing.md)

## Proof depends on

- [Cache-miss upper bound for work stealing on nested-parallel computations](cache-complexity-of-randomized-work-stealing.md)
- [Time bound for randomized work stealing](time-bound-for-randomized-work-stealing.md)

## Sources

- U. A. Acar, G. E. Blelloch and R. D. Blumofe, "The Data Locality of Work Stealing", *Theory of Computing Systems* 35(3):321–347, 2002, [doi:10.1007/s00224-002-1057-3](https://doi.org/10.1007/s00224-002-1057-3), Section 6 (Lemma 16, Theorem 17).
