# Hochbaum–Shmoys PTAS for makespan on identical machines

Hochbaum and Shmoys gave a polynomial-time approximation scheme for scheduling jobs on identical parallel machines to minimize the makespan, based on dual approximation: for a target $T$ either find a schedule of length at most $(1+\varepsilon)T$ or certify that no schedule of length $T$ exists.

**Theorem (Hochbaum and Shmoys, 1987).** An instance consists of an integer $m \ge 1$ of identical machines and $n \ge 1$ jobs with positive integer processing times $p_1, \dots, p_n$. A *schedule* is a map $\sigma \colon \{1, \dots, n\} \to \{1, \dots, m\}$; its *makespan* is $C_{\max}(\sigma) = \max_{1 \le i \le m} \sum_{j \colon \sigma(j) = i} p_j$, and $\mathrm{OPT}$ is the minimum makespan over all schedules. For every $\varepsilon > 0$ there is a deterministic algorithm that, on every instance, outputs a schedule $\sigma$ with

$$
C_{\max}(\sigma) \le (1 + \varepsilon)\,\mathrm{OPT},
$$

and whose running time is polynomial in the encoding length of the instance for each fixed $\varepsilon$; the source bounds it by $O\bigl((n/\varepsilon)^{1/\varepsilon^{2}}\bigr)$. Thus minimum makespan on identical machines has a polynomial-time approximation scheme.

## Expansion

The core is an *$\varepsilon$-dual approximation algorithm*: given a target $T$, it either outputs a schedule of makespan at most $(1+\varepsilon)T$ or correctly reports that $\mathrm{OPT} > T$. Jobs with $p_j > \varepsilon T$ are *long*; their sizes are rounded down to the grid $\varepsilon T \cdot (1+\varepsilon)^{i}$ or to multiples of $\varepsilon^{2} T$, leaving a constant number of size classes depending on $\varepsilon$, and at most $1/\varepsilon$ long jobs fit on one machine. A dynamic program over vectors of class counts (a bin-packing problem with a constant number of item types) decides whether the rounded long jobs fit on $m$ machines of capacity $T$; rounding back costs at most a factor $1+\varepsilon$. Short jobs are then added greedily to any machine with load at most $T$; if none exists, the total work exceeds $mT$, so $\mathrm{OPT} > T$. A binary search over $T$ between the trivial lower bound $\max\{\max_j p_j, \sum_j p_j / m\}$ and twice that value, with the dual algorithm as oracle, yields the scheme.

A formalization needs the dual-approximation-to-approximation conversion by binary search, the rounding of long jobs, the dynamic program for a constant number of job types, and the greedy placement of short jobs with its work-counting argument.

Key unstated prerequisites needed before this node is ready for formalization:

- Lower bound $\mathrm{OPT} \ge \max\{\max_j p_j,\ \frac{1}{m}\sum_j p_j\}$ (total work is at most $m$ times the makespan).
- Rounding lemma: rounding long jobs to $O(\varepsilon^{-2})$ size classes changes the load of a machine carrying at most $1/\varepsilon$ long jobs by at most a factor $1+\varepsilon$.
- Dynamic program deciding whether a multiset with a constant number $d$ of item types packs into $m$ bins of capacity $T$, in time polynomial in $n$ for fixed $d$.
- Binary search turning an $\varepsilon$-dual approximation algorithm into a $(1+\varepsilon)$-approximation algorithm.

## Depends on

- [Makespan](../../list-scheduling-on-identical-machines/makespan.md)
- [Polynomial-time approximation schemes](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-ptas.md)

## Proof depends on

- [Makespan](../../list-scheduling-on-identical-machines/makespan.md)
- [Polynomial-time approximation schemes](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-ptas.md)
- [Total work is at most $m$ times the makespan](../../list-scheduling-on-identical-machines/sum-le.md)

## Sources

- D. S. Hochbaum and D. B. Shmoys, "Using dual approximation algorithms for scheduling problems: theoretical and practical results", Journal of the ACM 34(1) (1987), 144–162, [https://doi.org/10.1145/7531.7535](https://doi.org/10.1145/7531.7535) (main result, as stated in the abstract: for each $\varepsilon$ an algorithm with relative error at most $\varepsilon$ running in time $O((n/\varepsilon)^{1/\varepsilon^{2}})$).
