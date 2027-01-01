# Path laws of Kingman's coalescent on a finite sample are consistent under restriction

Let $n$ be the sample size, with genes labeled from $1$ rather than $0$. For $n=0$ the only
partition is the empty partition. Restriction acts on each coordinate of a tuple of partitions:
it keeps the nonempty intersections of the blocks with the smaller sample.

Let $X^n$ be the
[continuous-time Markov chain path process](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md) with
[Kingman's partition rate matrix](partition-rate.md) on the partitions of $\{1, \dots, n\}$, started from the
partition into singletons. For every $k \ge 1$ and times $0 \le t_1 < \dots < t_k$, the restriction of
$(X^{n+1}_{t_1}, \dots, X^{n+1}_{t_k})$ to $\{1, \dots, n\}$ has the law of $(X^n_{t_1}, \dots, X^n_{t_k})$.

## Depends on

- [Set partitions of a labeled sample](sample-partition.md)
- [Pull-back of a finite partition along a map](../../../Combinatorics/set-partitions/block-sizes-and-pullbacks-of-set-partitions/comap.md)
- [Kingman's partition rate matrix](partition-rate.md)
- [Partition rate matrix is a rate matrix](is-rate-matrix-partition-rate.md)
- [Law of the driving step sequence of a Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Path process of a finite continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)

## Proof depends on

- [Restriction matrix on sample partitions](restrict-matrix.md)
- [Restriction intertwines Kingman's rate matrices](partition-rate-mul-restrict-matrix.md)
- [Intertwining passes to the exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md)
- [Time-$t$ marginal as a continuous-time chain transition](time-law-eq-ctmc-transition.md)
- [Consistency of the time-$t$ marginals](sum-time-law-restrict.md)
- [Measurability of the chain state at a fixed time](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-path.md)
- [Finite-dimensional distributions of the path process](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [Strong lumpability onto the image of a finite Markov chain](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/strong-lumpability-of-finite-markov-chains.md)

## Expansion

The remaining inputs are surjectivity of restriction on sample partitions and the
finite-dimensional law of the projected continuous-time chain under strong lumpability.

## Sources

- J. F. C. Kingman, "The coalescent", Stochastic Processes and their Applications 13 (1982), 235–248, <https://doi.org/10.1016/0304-4149(82)90011-4>, Sections 1–2 (the $n$-coalescent and its restriction property).
- N. Berestycki, *Recent progress in coalescent theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática (2009), preprint <https://arxiv.org/abs/0909.3985>, Section 2.1, the paragraph on consistency before Proposition 2.1.
