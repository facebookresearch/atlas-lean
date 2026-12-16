# `ρ` bounds a normalized triangular instance

Let `v q : Fin n → ℝ` with `v i ≥ 0`,
`q i ≥ 0` and `∑ q i ≤ 1`. If `triPriceRev v q p ≤ 1` at every positive price `p`, then
`∑ v i * q i ≤ alaeiRho`.

The objective `∑ v i * q i` is the ex ante revenue (6) of the triangular instance at this one
vector `q`, a number of the program, not the supremum `exAnteRevenue` over capacities; no
mechanism allocation is optimized in this objective. The price constraint holds at every positive
price. The source imposes (P3.1) for `p ≥ 1`; at `0 < p < 1` a sale has probability at most one,
so price revenue is at most `p < 1`. It can equal `p` if the sale is certain.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, program (P3) with the optimal anonymous revenue normalized to `1`.
