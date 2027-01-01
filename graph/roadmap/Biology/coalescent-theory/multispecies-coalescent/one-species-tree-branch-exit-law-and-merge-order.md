# One species-tree branch: exit law and merge order of the realized coalescent

Run Kingman's coalescent backwards along a branch of length $t \ge 0$ in
coalescent units. Let $X$ be the continuous-time Markov chain on partitions
of the $m \ge 1$ entering lineages, started from singletons. Each unordered
pair of blocks merges at rate one.
Under the law $\mathbb P$ of the driving steps, the number $J=|X_t|$ of
lineages leaving the top of the branch has law

$$\mathbb P(J=j)=g_{mj}(t),\qquad 1\le j\le m,$$

where $g_{mj}(t)$ denotes $q_{mj}(t)$ in [Tavaré's formula](../ancestral-lineage-counting-and-tavar-s-formula/tavare-prob.md).
Conditionally on $J=j$, whenever this event has positive probability, the
sequence of merging pairs has the law of the first $m-j$ choices under
[random joining](../ranked-labeled-histories-of-coalescent-trees/random-joining.md)
and is independent of the times of those mergers. Each choice is an
unordered pair of current lineages. For $j=m$ both lists are empty.

## Depends on

- [Set partitions of a labeled sample](../partition-valued-kingman-coalescent/sample-partition.md)
- [Kingman's partition rate matrix](../partition-valued-kingman-coalescent/partition-rate.md)
- [Number of blocks of a sample partition](../partition-valued-kingman-coalescent/num-blocks.md)
- [Law of the driving step sequence](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Jump chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-chain.md)
- [Jump times](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-time.md)
- [Tavaré's formula for the number of ancestral lineages](../ancestral-lineage-counting-and-tavar-s-formula/tavare-prob.md)
- [Ranked labeled history](../ranked-labeled-histories-of-coalescent-trees/ranked-history.md)
- [Ancestral partitions along a ranked history](../ranked-labeled-histories-of-coalescent-trees/partitions-of.md)
- [Random joining](../ranked-labeled-histories-of-coalescent-trees/random-joining.md)

## Proof depends on

- [Number of lineages leaving a branch of the realized coalescent](branch-counts-and-merger-orders/exit-count.md)
- [Probability of a prescribed merger order given the exit count](branch-counts-and-merger-orders/conditional-merger-order.md)
- [Independence of Kingman's holding times and jump chain](../partition-valued-kingman-coalescent/holding-times-and-jump-chain-of-kingman-s-n-coal.md)
- [Path value between consecutive jump times](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path-eq-of-mem.md)
- [Random-joining probability as a fraction of ranked histories](random-joining-real.md)

## Expansion

1. For the exit count, use the [finite-dimensional distributions](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md) at one time. Sum the [partition marginal](../partition-valued-kingman-coalescent/time-law-eq.md) over partitions with $j$ blocks to recover the [block-counting transition](../ancestral-lineage-counting-and-tavar-s-formula/exp-block-counting-generator-apply.md).
2. For $m\ge 2$, identify $J=j$ almost surely with $T_{m-j} \le t < T_{m-j+1}$, where $T_r$ is the $r$th jump time, $T_0=0$ and the [holding time](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-holding-time.md) at one block is infinite. Show that conditioning on this event preserves independence of the first $m-j$ pair choices from the merger times. Match the prescribed-order probabilities to prefixes of ranked histories, using the [lineage labeling convention](../ranked-labeled-histories-of-coalescent-trees/ranked-history.md).
3. Compare with the [branch step](branch-step.md) in the [multispecies coalescent](gene-tree-prob.md): apply the continuation to $j$, the [surviving lineages](merge-along.md) and the accumulated [clusters](clades-along.md), then average over merger orders and exit counts. Check $m=1$ separately and verify $J=m$ almost surely at $t=0$ using the [transition at time zero](../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-zero.md).

## Sources

- J. H. Degnan and L. A. Salter, [*Gene tree distributions under the coalescent process*](https://www.asc.ohio-state.edu/kubatko.2/degnan_salter2005.pdf), *Evolution* 59 (2005), p. 25, equation (1) (branch count); p. 28, first paragraph and equation (2) (equal-ordering model and branch factors); p. 30, equation (11) (specified order).
- N. Berestycki, [*Recent progress in coalescent theory*](https://arxiv.org/abs/0909.3985v1), lecture notes (2009), §2.1.1, p. 32, items 1–2 (finite coalescent); §2.1.3, pp. 37–38, second proof of Theorem 2.2 (independence before conditioning).
