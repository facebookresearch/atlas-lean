# Shrinkage

The `n × n` shrinkage matrix `D_λ = diag(√(λ / (λ + σ₁²)), …, √(λ / (λ + σ_d²)), 1, …, 1)`
for the ridge parameter `λ = lam`, with `σ₁, …, σ_d` given as `σ 0, …, σ (d - 1)` (in
`ridge_estimates`, the diagonal entries of `Σ` in a singular value decomposition `X = Q Σ Rᵀ`,
whose absolute values are, up to order, the singular values of `X`): its diagonal entry `i` is
`√(λ / (λ + (σ i)²))` for `i < d` and `1` for `d ≤ i < n`.
