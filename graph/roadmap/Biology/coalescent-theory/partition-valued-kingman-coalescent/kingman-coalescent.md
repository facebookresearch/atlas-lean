# Definition of Kingman's coalescent on the natural numbers

Let $\mathbb N=\{1,2,\ldots\}$ and let $\mathcal P$ be the set of [partitions](../../../SetTheory/sets-functions-relations/set-partition.md) of $\mathbb N$. For an integer $n\ge1$, put $[n]=\{1,\ldots,n\}$. The restriction of a partition $\pi\in\mathcal P$ to $[n]$ is the [partition](../../../SetTheory/sets-functions-relations/set-partition.md) of $[n]$

$$
\pi|_{[n]}=\{B\cap[n]:B\in\pi,\ B\cap[n]\ne\varnothing\}.
$$

A process $(\Pi_t)_{t\ge0}$ with values in $\mathcal P$ is called Kingman's coalescent if, for every integer $n\ge1$, the restricted process $(\Pi_t|_{[n]})_{t\ge0}$ has the law of a [Kingman $n$-coalescent](kingman-n-coalescent.md), with partitions of $[n]$ identified with $\mathcal P_n$ as on that page.

## Depends on

- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)
- [Kingman's n-coalescent](kingman-n-coalescent.md)

## Proof depends on

- Berestycki, Proposition 2.1, naming of Kingman's coalescent.

## Sources

- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática (2009), Proposition 2.1, arXiv copy PDF p. 33, <https://arxiv.org/abs/0909.3985>.
