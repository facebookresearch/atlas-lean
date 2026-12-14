# Consistent Poisson construction on the natural numbers

Let $\Lambda$ be a finite measure on $[0,1]$ with $\Lambda(\{0\})=0$. Write $[n]=\{1,\ldots,n\}$, let $\mathcal P_n$ denote the [partitions](../../../SetTheory/sets-functions-relations/set-partition.md) of $[n]$, and let $\mathcal P$ denote the partitions of $\mathbb N$.

Let $(p_i,t_i)$ be the points of a [Poisson point process](../../../Probability/infinite-divisibility-regular-variation/poisson-point-process-with-sigma-finite-intensity.md) on $(0,1]\times[0,\infty)$ with intensity $p^{-2}\Lambda(dp)\otimes dt$. For each $n\ge1$, let $\Pi^n$ be the process on $\mathcal P_n$ started from the partition of $[n]$ into singletons in which, at each time $t_i$, a [$p_i$-merger](p-merger.md) of the current partition is performed.

The laws of these processes are consistent under restriction. More precisely, if $\mathcal L$ denotes process law, then for integers $1\le m\le n$,

$$
\mathcal L\bigl(\Pi^n|_{[m]}\bigr)=\mathcal L(\Pi^m).
$$

There is a process $\Pi$ on $\mathcal P$ with these finite-restriction laws: for every integer $n\ge1$,

$$
\mathcal L\bigl(\Pi|_{[n]}\bigr)=\mathcal L(\Pi^n).
$$

Its law is uniquely determined by these finite-restriction laws.

## Depends on

- [The p-merger of a partition](p-merger.md)
- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)
- [Poisson point process with σ-finite intensity](../../../Probability/infinite-divisibility-regular-variation/poisson-point-process-with-sigma-finite-intensity.md)

## Proof depends on

- [Finite effective activity of Poisson mergers](poisson-mergers-finite-effective-activity.md)
- [Rate of a specified Poisson merger](poisson-mergers-specified-block-rate.md)
- [Pitman's consistency relation](merger-rate-consistent.md)
- [Path laws of the Λ-coalescent on a finite sample are consistent under restriction](path-laws-of-the-coalescent-on-a-finite-sample-a.md)
- Berestycki (2009), paragraph immediately following Theorem 3.2, consistency of the restrictions and the process on partitions of $\mathbb N$.

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009, Theorem 3.2 and the paragraph immediately following it. <https://arxiv.org/abs/0909.3985>
