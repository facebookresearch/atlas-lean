# Bias of the barnyard estimator

Let the number `N` of cells in a partition have a
probability law `μ` on `ℕ`, and observe `K ≥ 1` cell barcodes on a probability space, each from a
partition that holds at least one cell: the `k`-th has `N k` cells, numbered `0, …, N k - 1`, and
the set `A k` of its species-A cells, where `N k` and `A k` are measurable, `N k` has the law
`μ[|Ici 1]`, and the conditional law of `A k` given `N k` is `j ↦ setBer(Iio j, p)`
(`HasCondDistrib` with `setBernoulliIioKernel p`): each cell is of species A independently with
probability `p`, where `0 < p < 1`. The barcodes need not be independent. Let `x` be the fraction
of these barcodes that are mixed, holding cells of both species. Then the barnyard estimate
`m̂ = x / (2p(1 - p))` of the multiplet rate `m = Pr(N ≥ 2 | N ≥ 1)` is unbiased, `E[m̂] = m`, when
the multiplets are doublets, in the sense that `Pr(N ≥ 3) = 0`, and biased upward, `E[m̂] > m`,
otherwise.

For `p = 1 / 2`, `m̂ = 2x` is the estimate of G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049,
Methods, "Alignment, barcode assignment and UMI counting", who define the multiplet rate of
human–mouse mixtures as twice the rate of cell barcodes with significant counts from both
species.

J. D. Bloom, PeerJ 6 (2018), e5578, Results, Table 1 and its notes, finds that twice the fraction
of mixed droplets overestimates the multiplet frequency of an equal mixture at high multiplet
frequencies, because it ignores multiplets of more than two cells.
