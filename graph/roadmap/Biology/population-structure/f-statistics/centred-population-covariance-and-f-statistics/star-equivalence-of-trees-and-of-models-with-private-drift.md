# Star equivalence of trees and of models with private drift

Consider a real-valued, square-integrable [drift model](../patterson-s-f-statistics/drift-model.md) on a finite set $P$ of $n \ge 2$ populations, with lineage weights $w(i, e)$ and drift lengths $\ell_e$. Call it *star-equivalent* if it has the [$f_2$](../patterson-s-f-statistics/f2.md) matrix of a [star tree with nonnegative pendant lengths](f-equivalence-classes-of-drift-models.md).

1. **Private drift.** Suppose that for every edge $e$ with $\ell_e > 0$ there are a population $i_e$ and a number $c_e$ with $w(j, e) = c_e$ for all $j \ne i_e$. Then the model is star-equivalent, with the pendant lengths

    $$
    s_i = \sum_{e:\ \ell_e > 0,\ i_e = i} \bigl(w(i, e) - c_e\bigr)^2\, \ell_e .
    $$

2. **Trees.** Let the model be that of a rooted tree, so that $w(i, e)$ is $1$ if the edge $e$ lies on the path from the root to $i$, and $0$ otherwise. The model is star-equivalent if and only if for every edge $e$ with $\ell_e > 0$ the number of populations below $e$ is $0$, $1$, $n - 1$ or $n$, where a population $i$ is *below* $e$ if $e$ lies on the path from the root to $i$.

So a tree that separates two populations from two others by an edge of positive length is not star-equivalent. An admixture graph in which every edge of positive length leads to at most one of the populations of $P$ is star-equivalent, whatever its admixture proportions are.

## Depends on

- [Admixture-graph drift model](../patterson-s-f-statistics/drift-model.md)
- [f2 statistic](../patterson-s-f-statistics/f2.md)
- [Which drift models have the f-statistics of a star tree](f-equivalence-classes-of-drift-models.md)

## Proof depends on

- [f2 in the drift model](../patterson-s-f-statistics/f2-freq.md)
- [f4 in the drift model](../patterson-s-f-statistics/f4-freq.md)
- [Drift lengths are nonnegative](../patterson-s-f-statistics/len-nonneg.md)
- [A drift model is star-equivalent exactly if its f4 vanish and its f3 are nonnegative](star-equivalence-by-f3-and-f4-statistics.md)
- [On a tree no quartet is split by edges in two different ways](../../admixture-graph-models/tree-shaped-admixture-graphs-and-the-four-point/quartet-compatible-of-is-tree.md)
- [On a tree edges on a common lineage are traversed by nested sets](../../admixture-graph-models/tree-shaped-admixture-graphs-and-the-four-point/weight-laminar-of-is-tree.md)

## Expansion

A good expansion gives a page to each part. The second one uses that the sets of populations below two edges of a rooted tree are nested or disjoint, so that no edge can cancel the contribution of another one to a suitable $f_4$.

## Related topics

- [Star tree and admixture model have equal f2](f2-star-eq-f2-admix.md): an admixture model on three populations. It is star-equivalent exactly if $f_3(C; A, B) \ge 0$, although an edge leads to two of them.
- [Buneman split index and split weights of a tree metric](../../../phylogenetics/distance-methods/neighbor-joining/buneman-split-index-and-split-weights-of-a-tree.md)

## Sources

- The statement is derived here.
