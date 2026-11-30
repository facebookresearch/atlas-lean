# Speedup and parallel efficiency

Fix a computational task and a way of running it on $N \ge 1$ processing elements, and let $T(N) > 0$ be its measured wall-clock time to solution on $N$ elements, with $T(1)$ the time of the reference run on one element. The **speedup** and the **parallel efficiency** on $N$ elements are

$$S(N) = \frac{T(1)}{T(N)}, \qquad E(N) = \frac{S(N)}{N} = \frac{T(1)}{N\,T(N)} .$$

Two experimental protocols give these numbers different meanings.

- **Strong scaling.** The total problem is the same at every $N$. Perfect strong scaling is $T(N) = T(1)/N$, that is $S(N) = N$ and $E(N) = 1$.
- **Weak scaling.** The problem assigned to each element is the same at every $N$, so the total problem on $N$ elements is $N$ times the one-element problem. Writing $T_n(N)$ for the time of a problem of total size $n$ on $N$ elements, the **weak-scaling efficiency** is $E_{\mathrm w}(N) = T_n(1)/T_{Nn}(N)$, and perfect weak scaling is $E_{\mathrm w}(N) = 1$: the $N$-times larger problem on $N$ elements takes the time of the base problem on one.

Speedup compares two runs; it is not a property of an algorithm alone. Its value depends on the reference run (the best serial code, or the parallel code on one element), on the hardware and on the input, and a report of $S(N)$ states which reference it used. Superlinear values $S(N) > N$ can be observed, for example when the per-element working set starts to fit in cache; the models of [Amdahl's law](amdahl-s-law.md) and [Gustafson's law](gustafson-s-law.md) exclude them by assumption.

## Related topics

- [Work–span model and Brent's theorem](../work-span-model-and-brent-s-theorem/README.md): the corresponding notions for a computation DAG, where the work and span laws bound the length of every schedule.

## Sources

- B. Barney and D. Frederick, *Introduction to Parallel Computing Tutorial*, Lawrence Livermore National Laboratory, version of 16 June 2026, sections "General Parallel Computing Terminology" (observed speedup as serial wall-clock time over parallel wall-clock time) and "Potential Benefits, Limits and Costs of Parallel Programming", subsection "Scalability" (strong and weak scaling). <https://hpc.llnl.gov/documentation/tutorials/introduction-parallel-computing-tutorial>
- J. L. Gustafson, "Reevaluating Amdahl's law", *Communications of the ACM* 31(5) (1988), 532–533; author's web edition, fixed-size and scaled-size speedup. <http://www.johngustafson.net/pubs/pub13/amdahl.htm>
