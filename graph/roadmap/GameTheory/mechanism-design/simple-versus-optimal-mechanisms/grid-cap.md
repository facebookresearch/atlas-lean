# Capacities of the grid instance

`gridCap U us δ ζ m : Fin (m + 1) → ℝ`: the top
bidder `0` has capacity `δ`, and bidder `k + 1` (for `k < m`) has `θ ρₖ / u (k+1)`, where
`θ = (1 - 2ζ)²` and `ρₖ = gridBase U us m k`. The definition takes no `GridParams`: with division
by zero taken as zero, a grid value `u (k+1) = 0` gives capacity `0` (at `U = 5`, `us = 0`,
`m = 1`, bidder `1`). Under `GridParams` the grid value is positive, so its product with its
capacity is `θ ρₖ` (`GridParams.grid_rev`).
