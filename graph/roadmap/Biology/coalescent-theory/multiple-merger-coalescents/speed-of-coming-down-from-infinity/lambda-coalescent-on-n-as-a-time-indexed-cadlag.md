# The Λ-coalescent on the natural numbers

Let $\Lambda$ be a finite measure on $[0, 1]$. There is a process $(\Pi_t)_{t \ge 0}$ with values in the
partitions of $\mathbb N$, unique in law, such that for every $n$ the restriction of $\Pi$ to
$\{1, \dots, n\}$ has the finite-dimensional distributions of the path process with the
[Λ-coalescent rate matrix](../../coalescents/the-coalescent-rate-matrix-on-partitions-of-a-fi.md) $Q^\Lambda_n$ started from singletons. It can be chosen so that
every restriction has right-continuous paths with left limits, and its law is invariant under finite
permutations of $\mathbb N$. This is the Λ-coalescent.

## Depends on

- [The Λ-coalescent rate matrix on partitions of a finite sample](../../coalescents/the-coalescent-rate-matrix-on-partitions-of-a-fi.md)

## Proof depends on


- [Path laws of the Λ-coalescent on a finite sample are consistent under restriction](../../coalescents/path-laws-of-the-coalescent-on-a-finite-sample-a.md)
- [Kolmogorov extension theorem](../../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- [Total merger rate of a Λ-coalescent](../../coalescents/total-merger-rate.md)
- [The total merger rate in closed form](../../coalescents/total-merger-rate-eq.md)

## Expansion

Follow the rational-time construction for [Kingman's coalescent on the natural numbers](../../partition-valued-kingman-coalescent/kingman-coalescent-on-n-as-a-time-indexed-cadlag.md), with the Λ-coalescent rates. Apply Kolmogorov extension to the consistent laws on pairs of a sample size and a nonnegative rational time. For each finite sample, take right limits along rational times of the finite-state paths, which only coarsen as time increases. Prove that the resulting paths agree almost surely with the original coordinates simultaneously at every rational time. Summing the rates out of a partition with $b$ blocks counts one merger for each set of at least two blocks, so the total exit rate is the total merger rate $\lambda_b$, and $\max_{1\le b\le n}\lambda_b$ bounds the rates on each sample of size $n$. Use that bound to establish stochastic continuity of the finite chains and recover their prescribed joint laws at arbitrary real times.

## Sources

- J. Pitman, "Coalescents with multiple collisions", Annals of Probability 27 (1999), 1870–1902, <https://doi.org/10.1214/aop/1022874819>.
- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática (2009), preprint <https://arxiv.org/abs/0909.3985>, Section 3.1, Definitions 3.1 and 3.2 and the sentence between them.
