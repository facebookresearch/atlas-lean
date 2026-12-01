# Amdahl's law

**Model (fixed-size problem).** A task takes time $T(1) > 0$ on one processing element. A fraction $s \in [0, 1]$ of that time is serial and cannot be shared; the remaining fraction $1 - s$ divides perfectly among $N \ge 1$ elements, with no communication, synchronization or start-up overhead, so that

$$T(N) = T(1)\Big(s + \frac{1 - s}{N}\Big), \qquad S(N) = \frac{T(1)}{T(N)} = \frac{1}{s + (1 - s)/N} .$$

**Theorem.** In this model, for every integer $N \ge 1$:

1. $1 \le S(N) \le N$, with $S(N) = N$ if and only if $N = 1$ or $s = 0$; equivalently the [parallel efficiency](speedup-and-parallel-efficiency.md) satisfies $1/N \le E(N) \le 1$.
2. $S(N + 1) \ge S(N)$, with equality if and only if $s = 1$.
3. If $0 < s < 1$, then $S(N) < 1/s$ for every $N \ge 1$, and $S(N) \to 1/s$ as $N \to \infty$. If $s = 1$, then $S(N) = 1 = 1/s$ for every $N$. If $s = 0$, then $S(N) = N$.

So with a serial fraction $s > 0$ the speedup of a fixed-size problem is bounded by $1/s$ however many elements are used: a code that is 95 per cent parallel ($s = 0.05$) never runs more than twenty times faster. All three clauses follow from the formula for $S(N)$, since $s + (1 - s)/N$ is a convex combination of $1$ and $1/N$ that decreases in $N$ for $s < 1$.

Measured speedups usually lie below the model, because real runs add overheads that grow with $N$, so a serial fraction fitted to measurements absorbs those overheads as well as the truly serial work; the model also excludes the superlinear speedups that cache effects can produce. [Gustafson's law](gustafson-s-law.md) reads the same measurements under the assumption that the problem grows with $N$.

## Depends on

- [Speedup and parallel efficiency](speedup-and-parallel-efficiency.md)

## Sources

- J. L. Gustafson, "Reevaluating Amdahl's law", *Communications of the ACM* 31(5) (1988), 532–533; author's web edition, second paragraph: with serial time $s$ and parallel time $p$ on one processor and $s + p = 1$, speedup $= 1/(s + p/N)$, and the bound $1/s$ attributed to Amdahl's 1967 argument. <http://www.johngustafson.net/pubs/pub13/amdahl.htm>
- B. Barney and D. Frederick, *Introduction to Parallel Computing Tutorial*, Lawrence Livermore National Laboratory, version of 16 June 2026, section "Potential Benefits, Limits and Costs of Parallel Programming", subsection "Amdahl's Law": speedup $1/(P/N + S)$ with parallel fraction $P$ and serial fraction $S$, its limit $1/(1 - P)$, and the table of speedups for $P \in \{0.50, 0.90, 0.95, 0.99\}$. <https://hpc.llnl.gov/documentation/tutorials/introduction-parallel-computing-tutorial>
