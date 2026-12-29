# Poisson construction of the Λ-coalescent

Let $\Lambda$ be a finite measure on $[0, 1]$ with $\Lambda(\{0\}) = 0$. Take the points $(t_i, p_i, S_i)$ of a Poisson random measure with intensity $dt \otimes p^{-2}\Lambda(dp)\,\beta_p(dS)$, where $\beta_p$ is the Bernoulli subset measure of parameter $p$ on the positive integers, as in the [Poisson construction on a finite sample](poisson-construction-on-a-finite-sample.md), and at each time $t_i$ perform the $p_i$-merger whose participating blocks are those with index in $S_i$. The process $(\Pi_t)_{t \ge 0}$ on the partitions of the positive integers that this defines through its [consistent restrictions](consistency-of-the-poisson-construction.md) to $\{1, \dots, n\}$ is the [Λ-coalescent](../multiple-merger-coalescents/speed-of-coming-down-from-infinity/lambda-coalescent-on-n-as-a-time-indexed-cadlag.md): for every $n \ge 1$, its restriction to $\{1, \dots, n\}$ has right-continuous paths with left limits and the finite-dimensional distributions of the [path process](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) with the [Λ-coalescent rate matrix](the-coalescent-rate-matrix-on-partitions-of-a-fi.md) $Q^\Lambda_n$ started from the partition into singletons.

So while $b$ blocks are present, a given set of $k \ge 2$ of them merges at the rate $\lambda_{b,k} = \int_0^1 p^{k-2} (1 - p)^{b-k}\, \Lambda(dp)$ of [Pitman's merger rates](merger-rate.md): the measure $p^{-2}\Lambda(dp)$ is the rate at which a $p$-merger occurs.

## Depends on

- [Poisson construction of the Λ-coalescent on a finite sample](poisson-construction-on-a-finite-sample.md)
- [Consistency of the Poisson construction across sample sizes](consistency-of-the-poisson-construction.md)
- [The Λ-coalescent on the natural numbers](../multiple-merger-coalescents/speed-of-coming-down-from-infinity/lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)
- [The Λ-coalescent rate matrix on partitions of a finite sample](the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Pitman's merger rate](merger-rate.md)

## Proof depends on

- [The Poisson construction on a finite sample is the Λ-coalescent of that sample](poisson-construction-is-the-sample-coalescent.md)
- [Finitely many mergers in bounded time in the Poisson construction](finitely-many-poisson-mergers-in-bounded-time.md)

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009, read in arXiv:0909.3985v1, <https://arxiv.org/abs/0909.3985v1>, Section 3.1.3, Theorem 3.2 and the paragraph after it (p. 70), which presents the construction among Pitman's structure theorems.
- J. Pitman, *Coalescents with multiple collisions*, Ann. Probab. 27 (1999), 1870–1902, <https://doi.org/10.1214/aop/1022874819> (not read; unverified).
