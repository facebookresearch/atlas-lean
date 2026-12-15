# Optimality conditions for the graphical lasso

**Optimality conditions for the graphical lasso** (Friedman, Hastie and Tibshirani, equation
(2.6)): for `ρ ≥ 0` and a symmetric `S`, a positive definite `Θ` maximizes
`log det Θ - tr (S Θ) - ρ ∑ᵢⱼ |Θᵢⱼ|` over positive definite matrices iff, with `W = Θ⁻¹`,
`W - S - ρ Γ = 0` for some `Γ` with `Γᵢⱼ = sign Θᵢⱼ` where `Θᵢⱼ ≠ 0` and `Γᵢⱼ ∈ [-1, 1]` where
`Θᵢⱼ = 0`.
