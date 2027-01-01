# p-merger of a partition of a finite sample

Let $n \ge 1$ and let $\pi$ be a [partition](../partition-valued-kingman-coalescent/sample-partition.md) of $\{1, \dots, n\}$, with blocks $B_1, \dots, B_b$ numbered in increasing order of their least elements. For a set $S$ of positive integers, the **merger of $\pi$ along $S$** is defined as follows:

- if $S$ contains at least two of the indices $1, \dots, b$, it is the partition obtained from $\pi$ by [merging into one block](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/merge-parts.md) the blocks $B_j$ with $j \in S$, every other block being kept;
- if $S$ contains at most one of the indices $1, \dots, b$, it is $\pi$ itself.

For $p \in [0, 1]$, a **$p$-merger** of $\pi$ is the merger of $\pi$ along a random set $S$ whose law is the [Bernoulli subset measure](../../../Probability/random-fields/independent-bernoulli-sampling-of-a-subset/the-bernoulli-subset-measure.md) of parameter $p$ on the positive integers. So each block takes part independently with probability $p$, and the blocks that take part merge into one block.

## Depends on

- [Set partitions of a labeled sample](../partition-valued-kingman-coalescent/sample-partition.md)
- [Merging a set of blocks into one](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/merge-parts.md)
- [The Bernoulli subset measure](../../../Probability/random-fields/independent-bernoulli-sampling-of-a-subset/the-bernoulli-subset-measure.md)

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009, read in arXiv:0909.3985v1, <https://arxiv.org/abs/0909.3985v1>, Section 3.1.3: the operation $\star$ defined after (54) (p. 67), and Definition 3.3 with the random partition $\kappa_p$ before it (p. 68).
