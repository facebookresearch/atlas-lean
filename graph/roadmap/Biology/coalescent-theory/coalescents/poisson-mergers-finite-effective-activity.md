# Finite effective activity of Poisson mergers

Let $\Lambda$ be a finite measure on $[0,1]$ with $\Lambda(\{0\})=0$, and let $n\ge1$ be an integer. Write $[n]=\{1,\ldots,n\}$. Let $(p_i,t_i)$ be the points of a [Poisson point process](../../../Probability/infinite-divisibility-regular-variation/poisson-point-process-with-sigma-finite-intensity.md) on $(0,1]\times[0,\infty)$ with intensity

$$
p^{-2}\Lambda(dp)\otimes dt,
$$

and run the following dynamics on [partitions](../../../SetTheory/sets-functions-relations/set-partition.md) of $[n]$, started from the partition of $[n]$ into singletons: at each time $t_i$, a [$p_i$-merger](p-merger.md) of the current partition is performed. A point is effective if its merger changes the partition of $[n]$.

Almost surely, each bounded time interval contains only finitely many effective points.

## Depends on

- [The p-merger of a partition](p-merger.md)
- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)
- [Poisson point process with σ-finite intensity](../../../Probability/infinite-divisibility-regular-variation/poisson-point-process-with-sigma-finite-intensity.md)

## Proof depends on

- [The p-merger of a partition](p-merger.md)
- Berestycki (2009), Section 3.1.3, paragraph on ignoring mergers involving fewer than two blocks.
- Berestycki (2009), paragraph immediately following Theorem 3.2, finite pair-coalescence rate and well-definedness of each finite restriction.

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009, Section 3.1.3, Theorem 3.2 and the paragraph immediately following it. <https://arxiv.org/abs/0909.3985>
