# Feasibility of the grid instance for (P3)

Under `GridParams`, for every price `p > 0`,
`triPriceRev (gridValue U us δ m) (gridCap U us δ ζ m) p ≤ 1`. The source imposes (P3.1) for
`p ≥ 1`; here the cap is stated for all `p > 0`, since a price `0 < p < 1` earns at most `p`. The
proof checks the bidder values only (`triPriceRev_le_of_le_at_values`), with the factors `1 - q̄`
kept.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, pp. 6–8, (P2.1) and (P3.1) for `p ≥ 1`, and p. 6, `PriceRev(I, p) < 1` for `p ∈ [0, 1)`.
