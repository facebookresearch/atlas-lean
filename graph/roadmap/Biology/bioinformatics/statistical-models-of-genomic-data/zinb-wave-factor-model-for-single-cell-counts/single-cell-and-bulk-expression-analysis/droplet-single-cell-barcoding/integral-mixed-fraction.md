# Expected fraction of mixed barcodes

Let the number `N` of cells in a partition have a law
`μ` on `ℕ`, and observe `K ≥ 1` cell barcodes on a probability space, each from a partition that
holds at least one cell: the `k`-th has `N k` cells, numbered `0, …, N k - 1`, and the set `A k` of
its species-A cells, where `N k` and `A k` are measurable, `N k` has the law `μ[|Ici 1]`, and the
conditional law of `A k` given `N k` is `j ↦ setBer(Iio j, p)` (`HasCondDistrib` with
`setBernoulliIioKernel p`): each cell is of species A independently with probability
`p ∈ [0, 1]`. The barcodes need not be independent. Then the expected fraction `x` of these
barcodes that are mixed, holding cells of both species, is
`E[x] = Σ_{j ≥ 2} Pr(N = j | N ≥ 1) h_j(p)`, where `h_j(p) = 1 - p ^ j - (1 - p) ^ j`; the sum is
written over `j + 2` for `j ≥ 0`.

G. X. Y. Zheng et al., Nat. Commun. 8 (2017), 14049, Methods, "Alignment, barcode assignment and
UMI counting", define the multiplet rate of human–mouse mixtures as twice the rate of cell barcodes
with significant counts from both species.
