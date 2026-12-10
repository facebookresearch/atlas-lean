# Right-hand side of the sensitive–resistant Hahnfeldt model

At the constant doses `u, v`
and the state `x = (N₁, N₂, K)`, packed as `![N₁, N₂, K]`, the components are
`-λ₁ N₁ log ((N₁ + N₂) / K) - τ₁ N₁ + τ₂ N₂ - β₁ N₁ u`,
`-λ₂ N₂ log ((N₁ + N₂) / K) + τ₁ N₁ - τ₂ N₂` and
`-μ K + b (N₁ + N₂) - d (N₁ + N₂) ^ (2 / 3) K - β K u - γ K v`, with `Real.log` and `Real.rpow`.
A time-dependent dose schedule enters as `p.field (u t) (v t)`.

## Sources

- M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), System (1).
