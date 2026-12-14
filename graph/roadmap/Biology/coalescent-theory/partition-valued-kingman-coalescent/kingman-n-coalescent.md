# Kingman's n-coalescent

Let $n \ge 1$ be an integer and let $[n]=\{1,\ldots,n\}$. Identify $[n]$ with the sample $\{0,\ldots,n-1\}$ by $j\mapsto j-1$. Under this identification the [partitions](../../../SetTheory/sets-functions-relations/set-partition.md) of $[n]$ form the set $\mathcal P_n$ of [set partitions of the labeled sample](sample-partition.md), and the partition into singletons is $\bot$. A Kingman $n$-coalescent is a process $(\Pi^n_t)_{t\ge0}$ with values in $\mathcal P_n$ satisfying the following defining conditions:

1. $\Pi^n_0=\{\{1\},\ldots,\{n\}\}$, that is, $\Pi^n_0=\bot$.
2. Its law is the [path law](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md) $\mathbb P_\bot$ of the continuous-time Markov chain on $\mathcal P_n$ with [Kingman's partition rate matrix](partition-rate.md) $Q_n$ started at $\bot$. In the source's words, it is a strong Markov process in continuous time whose transition rate from $\pi$ to a distinct $\pi'$ is positive if and only if $\pi'$ [is obtained by merging two blocks of $\pi$](is-merge.md), and in that case equals $1$.

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)
- [Set partitions of a labeled sample](sample-partition.md)
- [Path law of a finite continuous-time Markov chain with a random start](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/ctmc-path-measure.md)
- [Partition obtained by merging two blocks](is-merge.md)
- [Rate matrix of Kingman's partition-valued coalescent](partition-rate.md)

## Proof depends on

- Berestycki, Section 2.1.1, defining conditions 1 and 2.

## Sources

- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática (2009), Section 2.1.1 (Definition), arXiv copy PDF pp. 32–33, <https://arxiv.org/abs/0909.3985>.
