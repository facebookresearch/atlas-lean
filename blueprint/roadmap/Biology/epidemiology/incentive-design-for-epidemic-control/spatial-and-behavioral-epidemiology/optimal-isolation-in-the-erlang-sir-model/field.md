# Field

The controlled cumulative SIR field, with `S = x 0`, `Yₖ = x k` (so `Yₙ = x (Fin.last n)`),
`μ = n * γ` and predecessor `Y₀ = 0`: `S' = -β * S * Yₙ` and
`Yₖ' = β * S * Yₙ - u * Yₖ - μ * (Yₖ - Yₖ₋₁)` for `k = 1, …, n`.
For the first infectious coordinate this gives `Y₁' = β * S * Yₙ - (μ + u) * Y₁`.
