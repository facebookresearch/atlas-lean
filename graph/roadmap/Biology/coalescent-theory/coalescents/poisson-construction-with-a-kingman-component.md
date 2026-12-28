# Poisson construction of a Λ-coalescent with a Kingman component

Let $\Lambda$ be a finite measure on $[0, 1]$, let $\rho = \Lambda(\{0\})$, and let $\hat\Lambda = \Lambda - \rho\,\delta_0$ be its restriction to $(0, 1]$. Take the Poisson random measure of the [Poisson construction on a finite sample](poisson-construction-on-a-finite-sample.md) for $\hat\Lambda$ and, independently of it, independent [Poisson processes](../../../Probability/point-processes/poisson-processes/is-poisson-process.md) $M^{ij}$ of rate $\rho$, one for each pair of positive integers $i \lt j$. For $n \ge 1$, let $\Pi^n$ be the process of partitions of $\{1, \dots, n\}$ that starts from the partition into singletons, performs the mergers of the Poisson construction for $\hat\Lambda$ at its $n$-effective points and, in addition, at each jump time of a process $M^{ij}$ with $j \le n$, [merges](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/merge-parts.md) the $i$-th and $j$-th blocks of its current value, numbered in increasing order of their least elements, when that value has at least $j$ blocks.

Then almost surely every bounded time interval contains only finitely many of these merger times, at distinct times, and the processes $\Pi^n$ are consistent: the restriction of $\Pi^{n+1}_t$ to $\{1, \dots, n\}$ is $\Pi^n_t$ for every $n$ and $t$. Each $\Pi^n$ has the finite-dimensional distributions of the [path process](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) with the [Λ-coalescent rate matrix](the-coalescent-rate-matrix-on-partitions-of-a-fi.md) $Q^\Lambda_n$ started from the partition into singletons, and the process on the partitions of the positive integers whose restrictions are the $\Pi^n$ is the [Λ-coalescent](../multiple-merger-coalescents/speed-of-coming-down-from-infinity/lambda-coalescent-on-n-as-a-time-indexed-cadlag.md). So the atom of $\Lambda$ at $0$ adds binary mergers, each pair of blocks merging at rate $\rho$, to the $p$-mergers driven by $p^{-2}\hat\Lambda(dp)$. For $\rho = 0$ this is the [Poisson construction of the Λ-coalescent](poisson-construction-gives-the-lambda-coalescent.md).

## Depends on

- [Poisson construction of the Λ-coalescent on a finite sample](poisson-construction-on-a-finite-sample.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Merging a set of blocks into one](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/merge-parts.md)
- [The Λ-coalescent rate matrix on partitions of a finite sample](the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [The Λ-coalescent on the natural numbers](../multiple-merger-coalescents/speed-of-coming-down-from-infinity/lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)

## Proof depends on

- [Poisson construction of the Λ-coalescent](poisson-construction-gives-the-lambda-coalescent.md)
- [The Poisson construction on a finite sample is the Λ-coalescent of that sample](poisson-construction-is-the-sample-coalescent.md)
- [Consistency of the Poisson construction across sample sizes](consistency-of-the-poisson-construction.md)
- [Finitely many mergers in bounded time in the Poisson construction](finitely-many-poisson-mergers-in-bounded-time.md)
- [Poisson construction of finite Markov chains by random maps](../../../Probability/markov-chains/finite-continuous-time-markov-chains/poisson-maps-for-finite-markov-chains.md)
- [Superposition](../../../Probability/point-processes/poisson-processes/add.md)
- [Mapping theorem](../../../Probability/point-processes/poisson-point-processes/map-map.md)
- [Kingman's coalescent](merger-rate-dirac-zero.md)
- [Pitman's integral formula for merger rates when $2 \le k \le b$](merger-rate-of-le.md)

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009, read in arXiv:0909.3985v1, <https://arxiv.org/abs/0909.3985v1>, Section 3.1.3, the decomposition (60) and Corollary 3.1 (pp. 70–71).
