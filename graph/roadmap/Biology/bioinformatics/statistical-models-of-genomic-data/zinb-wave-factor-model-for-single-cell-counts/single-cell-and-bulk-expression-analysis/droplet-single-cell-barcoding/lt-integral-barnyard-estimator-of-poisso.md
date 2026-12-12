# Under Poisson loading the barnyard estimator is strictly biased upward

Let the number `N`
of cells in a partition be Poisson with mean `r > 0`, and observe `K ≥ 1` cell barcodes on a
probability space, each from a partition that holds at least one cell: the `k`-th has `N k` cells,
numbered `0, …, N k - 1`, and the set `A k` of its species-A cells, where `N k` and `A k` are
measurable, `N k` has the law `Po(r)[|Ici 1]`, and the conditional law of `A k` given `N k` is
`j ↦ setBer(Iio j, p)` (`HasCondDistrib` with `setBernoulliIioKernel p`): each cell is of species
A independently with probability `p`, where `0 < p < 1`. The barcodes need not be independent.
Let `x` be the fraction of these barcodes that are mixed, holding cells of both species.
Partitions of three or more cells have positive probability, so `E[x] > 2p(1 - p) m(r)` and the
barnyard estimate `m̂ = x / (2p(1 - p))` satisfies `E[m̂] > m(r)`, where
`m(r) = 1 - r / (e^r - 1)` is the multiplet fraction.

For `p = 1 / 2`, `m̂ = 2x` is the estimate of G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049,
Methods, "Alignment, barcode assignment and UMI counting", who define the multiplet rate of
human–mouse mixtures as twice the rate of cell barcodes with significant counts from both
species.

J. D. Bloom, PeerJ 6 (2018), e5578, Results, Table 1 and its notes, finds that twice the fraction
of mixed droplets overestimates the multiplet frequency of an equal mixture at high multiplet
frequencies, because it ignores multiplets of more than two cells.
