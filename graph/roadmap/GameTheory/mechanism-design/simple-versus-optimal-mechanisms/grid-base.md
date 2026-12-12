# The base increment of grid bidder `k`

For reals `U`, `us` and naturals `m`, `k`,
`gridBase U us m k = exp (R (u (k+1)) - R (u k)) - 1`, with `u = gridPoint U us m`. It is a total
formula. Outside `GridParams` it can be negative: at `U = 2`, `us = 3`, `m = 1`, `k = 0` it
is `exp (R 3 - R 2) - 1 < 0`. Under `GridParams` and `k < m` the grid is descending,
`u (k+1) < u k`, and the increment lies in `[0, 2ζ]` (`GridParams.base_mem`). Grid bidder `k + 1`
has revenue `θ` times this base, `θ = (1 - 2ζ)²` (`GridParams.grid_rev`).

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, §3, p. 9, equations (8) and (P5.1): for values `v̄₂ ≥ ⋯ ≥ v̄ₙ` in decreasing order, the canonical (unscaled) revenue is `v̄ₖ q̄ₖ = exp (V(v̄ₖ) - V(v̄ₖ₋₁)) - 1` at successive indices.
