# Poisson construction of the Λ-coalescent on a finite sample

Let $\Lambda$ be a finite measure on $[0, 1]$ with $\Lambda(\{0\}) = 0$. On the set $(0, 1] \times \mathcal P$, where $\mathcal P$ is the set of all sets of positive integers, let $\mu_\Lambda$ be the measure

$$
\mu_\Lambda(dp, dS) = p^{-2}\, \Lambda(dp)\, \beta_p(dS),
$$

where $\beta_p$ is the [Bernoulli subset measure](../../../Probability/random-fields/independent-bernoulli-sampling-of-a-subset/the-bernoulli-subset-measure.md) of parameter $p$ on the positive integers. It gives mass at most $\varepsilon^{-2}\Lambda([0, 1])$ to $(\varepsilon, 1] \times \mathcal P$ for every $\varepsilon > 0$, so it is σ-finite. Let $N$ be a [Poisson random measure](../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md) on $[0, \infty) \times (0, 1] \times \mathcal P$ with intensity $dt \otimes \mu_\Lambda$, and write $N = \sum_i \delta_{(t_i, p_i, S_i)}$ for its points. Each point carries, besides its time $t_i$ and its parameter $p_i$, the set $S_i$ of indices whose coin tosses succeed in the $p_i$-merger performed at time $t_i$.

For $n \ge 1$, a point $(t_i, p_i, S_i)$ is **$n$-effective** if $S_i$ contains at least two of $1, \dots, n$. Let $E_n$ be the event that every bounded time interval contains only finitely many $n$-effective points and that no two of them have the same time. On $E_n$, the **Poisson construction on $\{1, \dots, n\}$** is the process $(\Pi^n_t)_{t \ge 0}$ with values in the partitions of $\{1, \dots, n\}$ such that, for every $t \ge 0$, $\Pi^n_t$ is obtained from the partition into singletons $\{\{1\}, \dots, \{n\}\}$ by performing successively, in increasing order of their times, the [mergers](p-merger-of-a-partition-of-a-finite-sample.md) along $S_i$ of all $n$-effective points $(t_i, p_i, S_i)$ with $t_i \le t$. So $\Pi^n$ is constant between consecutive $n$-effective times, and at such a time $t_i$ it jumps from its value just before $t_i$ to the merger of that value along $S_i$.

Off $E_n$, $\Pi^n_t$ is the partition into singletons for every $t \ge 0$. For $n = 1$ no point is $1$-effective, and $\Pi^1_t = \{\{1\}\}$ for every $t$.

## Depends on

- [p-merger of a partition of a finite sample](p-merger-of-a-partition-of-a-finite-sample.md)
- [Poisson random measure with σ-finite intensity](../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [The Bernoulli subset measure](../../../Probability/random-fields/independent-bernoulli-sampling-of-a-subset/the-bernoulli-subset-measure.md)
- [Set partitions of a labeled sample](../partition-valued-kingman-coalescent/sample-partition.md)

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009, read in arXiv:0909.3985v1, <https://arxiv.org/abs/0909.3985v1>, Section 3.1.3, Theorem 3.2 and the paragraph after it (p. 70), with Definition 3.3 (p. 68).
