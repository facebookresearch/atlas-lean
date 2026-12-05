# Cache-miss upper bound for work stealing on nested-parallel computations

On a $P$-processor shared-memory machine where each processor has a private simple cache of $C$ blocks, randomized work stealing on a nested-parallel computation incurs at most $2 C \tau$ additional cache misses beyond the sequential execution, where $\tau$ is the number of steals.

Consider a race-free *nested-parallel computation* (represented by a series-parallel DAG of work $T_1$ and critical-path span $T_\infty$) executed on a hardware-controlled shared-memory machine with $P \ge 1$ processors, each equipped with a private simple cache (such as LRU or direct-mapped) of $C \ge 1$ blocks, assuming no false sharing. Let $M_1(C)$ be the number of cache misses incurred by the sequential depth-first execution on one processor, and let $M_P(C)$ be the total number of cache misses incurred across all $P$ processors by the randomized work-stealing scheduler.

**Theorem (Acar–Blelloch–Blumofe Data Locality Bound).**

**1. Deterministic steal-drift bound (Section 5, Theorem 12).** In every $P$-processor work-stealing execution of a nested-parallel computation that performs $\tau$ successful steals,

$$
M_P(C) \le M_1(C) + 2 C \tau.
$$

**2. Expected cache-miss bound (Section 6, Lemma 16 and Theorem 17).** Under randomized work stealing where a cache miss takes time $m \ge 1$ and a steal takes time $s \ge 1$, the expected number of steals satisfies $\mathbb{E}[\tau] = O(\lceil m / s \rceil P T_\infty)$, yielding expected total cache misses

$$
\mathbb{E}[M_P(C)] \le M_1(C) + O\!\left(\left\lceil \frac{m}{s} \right\rceil C P T_\infty\right).
$$

## Proof sketch

Partition the $P$-processor execution into *drifts*: maximal contiguous instruction segments executed by one processor without performing or suffering a steal and without stalling at a join. By Acar, Blelloch, and Blumofe's Section 5 analysis (Theorem 3 and Lemma 11), in a nested-parallel (series-parallel) computation each steal creates at most two new drifts whose execution order diverges from the sequential depth-first schedule, so the total number of non-sequential drift boundaries is at most $2\tau$. Within each drift, instructions follow the exact sequential depth-first order, so comparing each processor's simple cache against the sequential cache at the same instruction shows at most $C$ additional cold/conflict misses per drift boundary before the cache state matches the sequential cache state, yielding $M_P(C) \le M_1(C) + 2C\tau$. Combining with the Section 6 steal bound $\mathbb{E}[\tau] = O(\lceil m/s \rceil P T_\infty)$ (Lemma 16) gives Theorem 17.

## Depends on

- [Computation DAG](../work-span-model-and-brent-s-theorem/dag.md)
- [Time bound for randomized work stealing](time-bound-for-randomized-work-stealing.md)

## Proof depends on

- [Time bound for randomized work stealing](time-bound-for-randomized-work-stealing.md)

## Sources

- U. A. Acar, G. E. Blelloch and R. D. Blumofe, "The Data Locality of Work Stealing", *Theory of Computing Systems* 35(3):321–347, 2002, [doi:10.1007/s00224-002-1057-3](https://doi.org/10.1007/s00224-002-1057-3), Section 5 (Theorem 3, Lemma 11, Theorem 12) and Section 6 (Lemma 16, Theorem 17).
