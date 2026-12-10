# The expected mixed-barcode fraction is at least `2p(1 - p)` times the multiplet rate

Let
the number `N` of cells in a partition have a probability law `μ` on `ℕ`, and observe `K ≥ 1` cell
barcodes on a probability space, each from a partition that holds at least one cell: the `k`-th
has `N k` cells, numbered `0, …, N k - 1`, and the set `A k` of its species-A cells, where `N k`
and `A k` are measurable, `N k` has the law `μ[|Ici 1]`, and the conditional law of `A k` given
`N k` is `j ↦ setBer(Iio j, p)` (`HasCondDistrib` with `setBernoulliIioKernel p`): each cell is of
species A independently with probability `p`, where `0 < p < 1`. The barcodes need not be
independent. Then the expected fraction `x` of these barcodes that are mixed, holding cells of both
species, satisfies `E[x] ≥ 2p(1 - p) m`, where `m = Pr(N ≥ 2 | N ≥ 1)` is the multiplet rate, with
equality exactly when no partition holds three or more cells, in the sense that
`Pr(N ≥ 3) = 0`.

G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049, Methods, "Alignment, barcode assignment and
UMI counting", define the multiplet rate of human–mouse mixtures as twice the rate of cell barcodes
with significant counts from both species.
