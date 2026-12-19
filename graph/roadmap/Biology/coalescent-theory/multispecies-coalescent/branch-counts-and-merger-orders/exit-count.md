# Number of lineages leaving a branch of the realized coalescent

Let $m \ge 1$ be the number of distinct lineages entering a branch of length
$t \ge 0$, measured in units of $2N$ generations for constant diploid effective
population size $N$. Trace their ancestry backwards along the branch. Let
$X$ be the continuous-time Markov chain on partitions of the $m$ labels,
started from singletons, in which each unordered pair of blocks merges at
rate one. Write $\mathbb P$ for the law of the steps driving this path.

For each integer $1 \le j \le m$, the number $|X_t|$ of blocks at the top
of the branch satisfies

$$\mathbb P\bigl(|X_t|=j\bigr) = q_{mj}(t),$$

where $q_{mj}(t)$ is [Tavaré's formula](../../ancestral-lineage-counting-and-tavar-s-formula/tavare-prob.md)
(see the [equivalence of the product and factorial forms](../../../detecting-selection/genealogy-based-inference-of-selection/lineage-prob-eq-tavare-prob.md)).
The event $|X_t|=m$ means that no merger occurred on the branch.

## Depends on

- [Set partitions of a labeled sample](../../partition-valued-kingman-coalescent/sample-partition.md)
- [Number of blocks of a sample partition](../../partition-valued-kingman-coalescent/num-blocks.md)
- [Kingman's partition rate matrix](../../partition-valued-kingman-coalescent/partition-rate.md)
- [Law of the driving step sequence](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Tavaré's formula for the number of ancestral lineages](../../ancestral-lineage-counting-and-tavar-s-formula/tavare-prob.md)

## Proof depends on

- [Kingman's partition rate matrix is a rate matrix](../../partition-valued-kingman-coalescent/is-rate-matrix-partition-rate.md)
- [Measurability of the chain state at a fixed time](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-path.md)
- [Finite-dimensional distributions of the path](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [Time-$t$ marginal as a continuous-time chain transition](../../partition-valued-kingman-coalescent/time-law-eq-ctmc-transition.md)
- [Time-$t$ partition marginal via Tavaré's formula](../../partition-valued-kingman-coalescent/time-law-eq-tavare-prob.md)
- [Kingman's formula sums to one at a fixed block count](../../partition-valued-kingman-coalescent/sum-kingman-prob.md)

## Sources

- J. H. Degnan and L. A. Salter, [*Gene tree distributions under the coalescent process*](https://www.asc.ohio-state.edu/kubatko.2/degnan_salter2005.pdf), *Evolution* 59 (2005), p. 25, equation (1) and the preceding paragraphs (branch probability, time scale and no-merger case); p. 29, equation (7) (exit count).
- N. Berestycki, [*Recent progress in coalescent theory*](https://arxiv.org/abs/0909.3985v1), lecture notes (2009), §2.1.1, p. 32, items 1–2 (initial partition and transition rates).
