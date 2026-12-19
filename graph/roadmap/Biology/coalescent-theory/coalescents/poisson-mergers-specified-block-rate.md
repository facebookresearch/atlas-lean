# Rate of a specified Poisson merger

Let $\Lambda$ be a finite measure on $[0,1]$ with $\Lambda(\{0\})=0$, and let $n\ge1$ be an integer. Let $(p_i,t_i)$ be the points of a [Poisson point process](../../../Probability/infinite-divisibility-regular-variation/poisson-point-process-with-sigma-finite-intensity.md) on $(0,1]\times[0,\infty)$ with intensity $p^{-2}\Lambda(dp)\otimes dt$, and, on [partitions](../../../SetTheory/sets-functions-relations/set-partition.md) of $\{1,\ldots,n\}$ started from the partition into singletons, perform a [$p_i$-merger](p-merger.md) of the current partition at each time $t_i$.

Let $b$ and $k$ be integers with $2\le k\le b$. When the finite restriction has $b$ blocks, fix a specified set $A$ of $k$ of those blocks. The rate at which a Poisson point selects exactly the blocks in $A$ and merges them is [Pitman's merger rate](merger-rate.md),

$$
\lambda_{b,k}=\int_0^1 p^{k-2}(1-p)^{b-k}\,\Lambda(dp).
$$

## Depends on

- [The p-merger of a partition](p-merger.md)
- [Pitman's merger rate](merger-rate.md)
- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)
- [Poisson point process with σ-finite intensity](../../../Probability/infinite-divisibility-regular-variation/poisson-point-process-with-sigma-finite-intensity.md)

## Proof depends on

- [The p-merger of a partition](p-merger.md)
- [Pitman's merger rate](merger-rate.md)
- Berestycki (2009), Section 3.1.3, displayed merger-rate formula for $p$-mergers with intensity $\nu(dp)$.
- Berestycki (2009), Theorem 3.2, Poisson intensity $p^{-2}\Lambda(dp)\otimes dt$.

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009, Theorem 3.1, Section 3.1.3, and Theorem 3.2. <https://arxiv.org/abs/0909.3985>
