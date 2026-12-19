# Probability of a prescribed merger order given the exit count

Let $m \ge 2$ distinct lineages enter a branch of length $t \ge 0$ in
coalescent units. Let $X$ be Kingman's continuous-time chain on partitions
of their labels, started from singletons, with each pair of blocks merging at
rate one. Under the law $\mathbb P$ of its driving steps, write $Y_r$ for the
partition after $r$ mergers and $J=|X_t|$ for the number of lineages leaving
the branch.

Fix an integer $1 \le j \le m$ with $\mathbb P(J=j)>0$ and put $c=m-j$.
Specify a merger order by partitions $\pi_0,\ldots,\pi_c$, starting from
singletons, with each $\pi_{r+1}$ obtained by merging two blocks of $\pi_r$.
The conditional probability of this particular order is

$$\mathbb P\bigl(Y_r=\pi_r\text{ for }0\le r\le c\mid J=j\bigr)
= \frac{1}{d_{mj}} = \prod_{k=j+1}^{m}\binom{k}{2}^{-1}.$$

Here $d_{mj}$ counts [all merger sequences](../num-merge-seqs.md) from $m$
lineages to $j$, not just those compatible with a specified gene tree.
For $j=m$ the order is empty and the product is $1$.

## Depends on

- [Set partitions of a labeled sample](../../partition-valued-kingman-coalescent/sample-partition.md)
- [Partition obtained by merging two blocks](../../partition-valued-kingman-coalescent/is-merge.md)
- [Number of blocks of a sample partition](../../partition-valued-kingman-coalescent/num-blocks.md)
- [Kingman's partition rate matrix](../../partition-valued-kingman-coalescent/partition-rate.md)
- [Law of the driving step sequence](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Jump chain of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-chain.md)
- [Number of merger sequences](../num-merge-seqs.md)

## Proof depends on

- [Independence of Kingman's holding times and jump chain](../../partition-valued-kingman-coalescent/holding-times-and-jump-chain-of-kingman-s-n-coal.md)
- [Path value between consecutive jump times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path-eq-of-mem.md)
- [Measurability of jump times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-jump-time.md)
- [Measurability of the jump chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-jump-chain.md)
- [Jump matrix of Kingman's coalescent](../../partition-valued-kingman-coalescent/jump-matrix.md)
- [Path probability of Kingman's jump chain](../../partition-valued-kingman-coalescent/path-prob.md)

## Sources

- J. H. Degnan and L. A. Salter, [*Gene tree distributions under the coalescent process*](https://www.asc.ohio-state.edu/kubatko.2/degnan_salter2005.pdf), *Evolution* 59 (2005), p. 28, first paragraph (equal probabilities given the counts, a model assumption); p. 29, discussion after equation (7) (no mergers); p. 30, equation (11) and the preceding pair choices (one specified order).
- N. Berestycki, [*Recent progress in coalescent theory*](https://arxiv.org/abs/0909.3985v1), lecture notes (2009), §2.1.1, p. 32, items 1–2 (finite coalescent); §2.1.3, pp. 37–38, second proof of Theorem 2.2 (independence of the successive partitions and holding times).
