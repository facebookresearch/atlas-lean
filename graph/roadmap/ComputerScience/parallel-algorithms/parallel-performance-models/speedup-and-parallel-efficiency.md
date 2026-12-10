# Speedup and parallel efficiency

Fix a computational task and a way of running it on $N \ge 1$ processing elements, and let $T(N) > 0$ be its measured wall-clock time to solution on $N$ elements, with $T(1)$ the time of the reference run on one element. The **speedup** and the **parallel efficiency** on $N$ elements are

$$S(N) = \frac{T(1)}{T(N)}, \qquad E(N) = \frac{S(N)}{N} = \frac{T(1)}{N\,T(N)} .$$

Two experimental protocols give these numbers different meanings.

- **Strong scaling.** The total problem is the same at every $N$. Perfect strong scaling is $T(N) = T(1)/N$, that is $S(N) = N$ and $E(N) = 1$.
- **Weak scaling.** The problem assigned to each element is the same at every $N$, so the total problem on $N$ elements is $N$ times the one-element problem. Writing $T_n(N)$ for the time of a problem of total size $n$ on $N$ elements, the **weak-scaling efficiency** is $E_w(N) = T_n(1)/T_{Nn}(N)$. Perfect weak scaling is $E_w(N) = 1$: the $N$-times larger problem on $N$ elements takes the time of the base problem on one. This is a different ratio from $E(N)$ for a fixed problem.

Speedup compares two runs; it is not a property of an algorithm alone. Its value depends on the reference run (the best serial code, or the parallel code on one element), on the hardware and on the input, and a report of $S(N)$ states which reference it used. Superlinear values $S(N) > N$ can be observed, for example when a problem too large for the memory of one element fits in the combined memory of several; the models of [Amdahl's law](amdahl-s-law.md) and [Gustafson's law](gustafson-s-law.md) exclude them by assumption.

## Related topics

- [Work–span model and Brent's theorem](../work-span-model-and-brent-s-theorem/README.md): the corresponding notions for a computation DAG, where the work and span laws bound the length of every schedule.

## Sources

- V. Weaver, *ECE 574: Cluster Computing*, Lecture 3, University of Maine, 4 February 2021, slides "Scalability", "Strong vs Weak Scaling", "Strong Scaling" and "Weak Scaling". The weak-scaling efficiency is given as $(t_1/t_N)\,100\%$ for fixed per-processor work; here it is written as a dimensionless fraction. <https://web.eece.maine.edu:443/~vweaver/classes/ece574_2021s/ece574_lec03.pdf>

- V. Eijkhout, *The Science of Computing* (The Art of HPC, volume 1), HTML edition retrieved 30 November 2026, Chapter 2, "Parallel Computing", Section 2.2.1.1, "Speedup and efficiency" (speedup $S_p = T_1/T_p$, efficiency $E_p = S_p/p$ with $0 < E_p \le 1$, the choice of $T_1$, and superlinear speedup) and Section 2.2.5, "Scalability" (strong scalability as near-perfect speedup at fixed problem size; weak scalability at fixed work per processor, reported as constant parallel run time). <https://theartofhpc.com/istc/parallel.html>

- B. Barney and D. Frederick, *Introduction to Parallel Computing Tutorial*, Lawrence Livermore National Laboratory, version of 16 June 2026, sections "General Parallel Computing Terminology" (observed speedup as serial wall-clock time over parallel wall-clock time) and "Potential Benefits, Limits and Costs of Parallel Programming", subsection "Scalability" (strong and weak scaling). <https://hpc.llnl.gov/documentation/tutorials/introduction-parallel-computing-tutorial>
- J. L. Gustafson, "Reevaluating Amdahl's law", *Communications of the ACM* 31(5) (1988), 532–533; author's web edition, fixed-size and scaled-size speedup. <http://www.johngustafson.net/pubs/pub13/amdahl.htm>
