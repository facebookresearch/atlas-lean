# The Λ-coalescent rate matrix on partitions of a finite sample

Let $\Lambda$ be a finite measure on $[0, 1]$ and let
[$\lambda_{b,k} = \int_0^1 x^{k-2} (1 - x)^{b-k}\, \Lambda(dx)$](merger-rate.md), $2 \le k \le b$, be Pitman's merger rates. For
$n \ge 1$ define the matrix $Q^\Lambda_n$ on the set $\mathcal P_n$ of partitions of $\{1, \dots, n\}$ by
$Q^\Lambda_n(\pi, \pi') = \lambda_{b,k}$ if $\pi$ has $b$ blocks and $\pi'$ is obtained from $\pi$ by merging
exactly one set of $k \ge 2$ of its blocks into one block, $Q^\Lambda_n(\pi, \pi') = 0$ for every other
$\pi' \ne \pi$, and $Q^\Lambda_n(\pi, \pi) = -\sum_{\pi' \ne \pi} Q^\Lambda_n(\pi, \pi')$. Then:

1. $Q^\Lambda_n$ is a rate matrix;
2. it is lumpable along the number of blocks, with lumped generator the
   [block-counting generator](block-counting-generator.md) of the Λ-coalescent;
3. it is exchangeable: $Q^\Lambda_n(\sigma\pi, \sigma\pi') = Q^\Lambda_n(\pi, \pi')$ for every permutation $\sigma$
   of $\{1, \dots, n\}$;
4. it is consistent under restriction: if $R$ is the matrix of the map $\mathcal P_{n+1} \to \mathcal P_n$
   that restricts a partition to $\{1, \dots, n\}$, then $Q^\Lambda_{n+1} R = R\, Q^\Lambda_n$.

For $\Lambda = \delta_0$ only pairwise mergers occur, at rate $1$, and $Q^\Lambda_n$ is
[Kingman's partition rate matrix](../partition-valued-kingman-coalescent/partition-rate.md).

## Depends on

- [Set partitions of a labeled sample](../partition-valued-kingman-coalescent/sample-partition.md)
- [Number of blocks of a sample partition](../partition-valued-kingman-coalescent/num-blocks.md)
- [Merger of one set of blocks](is-multi-merge.md)
- [Pitman's merger rates](merger-rate.md)
- [Λ-coalescent rate matrix on sample partitions](rate-matrix.md)
- [Rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Block-counting generator of a Λ-coalescent](block-counting-generator.md)
- [Pull-back of a finite partition along a map](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/comap.md)
- [Restriction matrix](../partition-valued-kingman-coalescent/restrict-matrix.md)
- [Kingman's partition rate matrix](../partition-valued-kingman-coalescent/partition-rate.md)

## Proof depends on

- [Nonnegativity of Λ-coalescent merger rates](merger-rate-nonneg.md)
- [Merger rates are bounded by the total mass of Λ](merger-rate-le-measure-univ.md)
- [Merging a set of blocks into one](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/merge-parts.md)
- [Number of fixed-cardinality subsets](../../../SetTheory/finite-sets/card-powerset-card.md)
- [Total merger rate of a Λ-coalescent](total-merger-rate.md)
- [Blocks of a partition pulled back along an equivalence](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/parts-comap-equiv.md)
- [Pull-back along an equivalence preserves the number of blocks](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/card-parts-comap-equiv.md)
- [Blocks of a pulled-back partition](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/mem-comap-parts.md)
- [Consistency of Pitman's merger rates](merger-rate-consistent.md)
- [Merger rates of the Dirac measure at zero](merger-rate-dirac-zero.md)
- [Lumpability of restriction for Kingman's coalescent](../partition-valued-kingman-coalescent/partition-rate-mul-restrict-matrix.md)

## Sources

- J. Pitman, "Coalescents with multiple collisions", Annals of Probability 27 (1999), 1870–1902, <https://doi.org/10.1214/aop/1022874819>.
- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática (2009), preprint <https://arxiv.org/abs/0909.3985>, Section 3.1, equation (52), Definitions 3.1 and 3.2 and Theorem 3.1.
