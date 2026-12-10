# Gustafson's law

**Model (scaled problem).** A run on $N \ge 1$ processing elements takes normalized time $s' + p' = 1$, where $s' \in [0, 1]$ is the time spent in serial parts and $p' = 1 - s'$ the time spent in parts executed in parallel by all $N$ elements. The problem is scaled so that one element would need time $s' + N p'$ for the same task: the serial part is executed once and each element's share of the parallel part is executed in turn. The **scaled speedup** is

$$S_{\mathrm{scaled}}(N) = \frac{s' + N p'}{s' + p'} = s' + N(1 - s') = N - (N - 1)\,s' .$$

**Theorem.** In this model, for every integer $N \ge 1$:

1. $S_{\mathrm{scaled}}$ is affine in $N$ with slope $1 - s'$, and $1 \le S_{\mathrm{scaled}}(N) \le N$, with $S_{\mathrm{scaled}}(N) = N$ if and only if $N = 1$ or $s' = 0$.
2. If $s' < 1$, then $S_{\mathrm{scaled}}(N) \to \infty$ as $N \to \infty$.
3. **Agreement with Amdahl's law.** Viewed as a fixed-size problem, the same task has one-element time $T(1) = s' + N p'$ and serial fraction $s = s'/(s' + N p')$ of $T(1)$. The speedup that [Amdahl's law](amdahl-s-law.md) assigns to this $s$ on $N$ elements, $1/(s + (1 - s)/N)$, equals $S_{\mathrm{scaled}}(N)$.

The two laws therefore do not conflict: they describe one computation with the serial fraction measured against different runs. Amdahl's law holds the problem fixed and measures the serial fraction on one element; Gustafson's law holds the parallel run time fixed and measures it on $N$ elements, and the one-element serial fraction $s$ then falls as $N$ grows. Which reading fits depends on the experiment: strong scaling or weak scaling ([Speedup and parallel efficiency](speedup-and-parallel-efficiency.md)). The first two clauses are immediate from the closed form; the third follows by substituting $s$ and simplifying $s + (1 - s)/N = (s' + p')/(s' + N p')$.

## Depends on

- [Speedup and parallel efficiency](speedup-and-parallel-efficiency.md)
- [Amdahl's law](amdahl-s-law.md)

## Sources

- J. L. Gustafson, "Reevaluating Amdahl's law", *Communications of the ACM* 31(5) (1988), 532–533; author's web edition, fifth paragraph: with $s'$ and $p'$ the serial and parallel times on the parallel system, a serial processor needs $s' + p' N$, so scaled speedup $= (s' + p' N)/(s' + p') = s' + p' N = N + (1 - N) s'$, credited there to E. Barsis. <http://www.johngustafson.net/pubs/pub13/amdahl.htm>
- B. Barney and D. Frederick, *Introduction to Parallel Computing Tutorial*, Lawrence Livermore National Laboratory, version of 16 June 2026, subsection "Scalability": weak scaling attributed to Gustafson, with the problem size per processor held fixed. <https://hpc.llnl.gov/documentation/tutorials/introduction-parallel-computing-tutorial>
