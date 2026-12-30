# Path laws of the Λ-coalescent on a finite sample are consistent under restriction

Let $\Lambda$ be a finite measure on $[0, 1]$ and let $X^n$ be the
[continuous-time Markov chain path process](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) with the
[Λ-coalescent rate matrix](the-coalescent-rate-matrix-on-partitions-of-a-fi.md) $Q^\Lambda_n$ started from the partition of $\{1, \dots, n\}$ into
singletons. Then $\mathbb P(X^n_t = \pi) = \exp(t Q^\Lambda_n)(\bot, \pi)$, its finite-dimensional
distributions are products of the matrices $\exp((t_{i+1} - t_i) Q^\Lambda_n)$, and the process
obtained by restricting $X^{n+1}$ to $\{1, \dots, n\}$ has the same finite-dimensional distributions as
$X^n$.

## Depends on

- [Set partitions of a labeled sample](../partition-valued-kingman-coalescent/sample-partition.md)
- [Pull-back of a finite partition along a map](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/comap.md)
- [Rate matrix of the Λ-coalescent](rate-matrix.md)
- [The Λ-coalescent rate matrix on partitions of a finite sample](the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
- [Path process of a finite continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the steps driving the Λ-coalescent](input-measure.md)
- [Transition semigroup of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [The finite-dimensional distribution of the Λ-coalescent](lambda-fdd.md)

## Proof depends on

- [The Λ-coalescent rate matrix on partitions of a finite sample](the-coalescent-rate-matrix-on-partitions-of-a-fi.md)
- [Finite-dimensional distributions of the path process](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [The finite-dimensional distributions of the Λ-coalescent path process](lambda-fdd-eq-input-measure-real.md)
- [Restriction matrix on sample partitions](../partition-valued-kingman-coalescent/restrict-matrix.md)
- [Intertwining passes to the exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md)
- [Strong lumpability onto the image of a finite Markov chain](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/strong-lumpability-of-finite-markov-chains.md)
- [Measurability of the chain state at a fixed time](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-path.md)
- [Finite additivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)

## Sources

- J. Pitman, "Coalescents with multiple collisions", Annals of Probability 27 (1999), 1870–1902, <https://doi.org/10.1214/aop/1022874819>.
- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática (2009), preprint <https://arxiv.org/abs/0909.3985>, Section 3.1, Definition 3.1 (consistency of the family of $n$-coalescents).
