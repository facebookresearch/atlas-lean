# Relabeling invariance of Kingman's n-coalescent

Let Kingman's $n$-coalescent act on the labelled sample $\{1, \dots, n\}$. For a permutation $\sigma$ of the labels, the $n$-coalescent is invariant in law under relabelling by $\sigma$: every pair of blocks merges at rate $1$ whatever their labels, so the generator commutes with the action of $\sigma$ on partitions. Berestycki (2009, Section 2.1.1) uses exactly this invariance of the $n$-coalescent under permutations of $\{1, \dots, n\}$ to conclude that Kingman's coalescent on $\mathbb N$ is exchangeable at every time $t > 0$, although its standard construction from pairwise exponential clocks favours lower labels.

## Depends on

- [Set partitions of a labeled sample](sample-partition.md)
- [Pull-back of a finite partition along a map](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/comap.md)
- [Merger of two blocks of a sample partition](is-merge.md)
- [Rate matrix of Kingman's partition-valued coalescent](partition-rate.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the driving step sequence](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Exchangeability of the jump chain](jump-law-comap-perm.md)
- [Exchangeability of the time-t marginal](time-law-comap-perm.md)
- [Kingman's formula is invariant under relabeling](kingman-prob-comap-perm.md)
- [Epoch lengths and branch counts in the marked Kingman model](../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/kingman-mutation-measure.md)
- [Poisson point process with finite intensity](../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)
- [Site-frequency counts from branch mutations](../site-frequency-spectrum/covariances-of-the-site-frequency-spectrum/sfs-count-as-branch-sum.md)
- [Number of segregating sites under infinite-sites mutation](../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/seg-sites.md)
- [Pairwise differences as mutations on the separating branches](../site-frequency-spectrum/pairwise-differences-under-poisson-mutation/pair-diff.md)
- [Mean number of pairwise differences](../site-frequency-spectrum/segregating-sites-and-pairwise-differences/mean-pair-diff.md)

## Proof depends on

- [Blocks of a partition pulled back along an equivalence](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/parts-comap-equiv.md)
- [Preservation of the number of blocks under pull-back along an equivalence](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/card-parts-comap-equiv.md)
- [Pull-back along an equivalence and its inverse](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/comap-symm-comap.md)
- [Nonnegative off-diagonal entries and zero row sums of the partition rate matrix](is-rate-matrix-partition-rate.md)
- [Measurability of the chain state at a fixed time](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-path.md)
- [Finite-dimensional distributions of the continuous-time chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [Jump matrix of Kingman's coalescent](jump-matrix.md)
- [Path probability of the Kingman coalescent jump chain](path-prob.md)
- [Independence of the holding times and the jump chain of Kingman's $n$-coalescent](holding-times-and-jump-chain-of-kingman-s-n-coal.md)
- [Mapping theorem for Poisson point processes](../../../Probability/point-processes/poisson-point-processes/map-map.md)

## Expansion

1. Invariance of the joint law of the entire jump chain and the holding times when every visited partition is pulled back along the same permutation and the holding time at each block count is left unchanged.
2. Separate target, not stated by Berestycki: invariance in law of the marked genealogy under relabelling of the partition-valued path and transport of each mutation point to the corresponding branch at the same time. Under the infinite-sites model, conditional on the genealogy, these points form a Poisson process with intensity proportional to branch length.
3. Separate target, not stated by Berestycki: invariance in law under relabelling of every symmetric sample statistic, including the site-frequency spectrum, the number of segregating sites and the mean number of pairwise differences. The same target includes a nonsymmetric example: the number of differences between two fixed labels.

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009, Section 2.1.1. <https://arxiv.org/abs/0909.3985>
