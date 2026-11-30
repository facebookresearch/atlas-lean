# Star discrepancy

Let $d \ge 1$ and let $x_1, \dots, x_n \in [0,1]^d$. For $a = (a_1, \dots, a_d) \in [0,1]^d$ write $[0, a) = \prod_{j=1}^d [0, a_j)$ for the *anchored box* with opposite corner $a$. The *local discrepancy* of the points at $a$ is

$$\delta(a) = \delta(a; x_1, \dots, x_n) = \frac1n \#\{1 \le i \le n : x_i \in [0, a)\} - \prod_{j=1}^d a_j,$$

the fraction of the points in $[0, a)$ minus the volume of $[0, a)$. The *star discrepancy* of the points is

$$D_n^* = D_n^*(x_1, \dots, x_n) = \sup_{a \in [0,1)^d} |\delta(a; x_1, \dots, x_n)|.$$

So $0 \le D_n^* \le 1$, and $D_n^*$ is small when every anchored box receives close to its fair share of the points. For $d = 1$ it is the Kolmogorov–Smirnov distance between the empirical distribution of $x_1, \dots, x_n$ and the uniform distribution on $[0,1]$.

An infinite sequence $x_1, x_2, \dots \in [0,1]^d$ is *uniformly distributed* if $D_n^*(x_1, \dots, x_n) \to 0$ as $n \to \infty$, and it is a *low-discrepancy sequence* if $D_n^*(x_1, \dots, x_n) = O(n^{-1}(\log n)^d)$ as $n \to \infty$. For comparison, independent uniform points satisfy $\limsup_{n\to\infty} \sqrt{2n}\, D_n^* / \sqrt{\log\log n} = 1$ almost surely (Chung for $d = 1$, Kiefer for $d \ge 1$, as quoted in the source).

## Depends on

Its statement uses only the notions recalled above.

## Sources

- A. B. Owen, *Practical Quasi-Monte Carlo Integration*, draft of January 2023, <https://artowen.su.domains/mc/practicalqmc.pdf>:
    - §15.2 (Discrepancy measures): the local discrepancy $\delta(a)$ and the star discrepancy, equation (15.2), and the remark that for $d = 1$ it is the Kolmogorov–Smirnov statistic;
    - §15.3 (Discrepancy rates): Theorem 15.2 (the law of the iterated logarithm for the star discrepancy of random points) and the definition of a low-discrepancy sequence;
    - §15.4: Definition 15.1 (uniformly distributed sequence).
