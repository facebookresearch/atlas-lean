# Optimality conditions for the weighted graphical lasso

**Optimality conditions for the weighted graphical lasso** (Friedman, Hastie and Tibshirani,
equation (2.6) and Remark 2.1): let the penalty matrix `P` be symmetric with nonnegative entries
and `S` be symmetric. A positive definite `Θ` is the estimate iff, with `W = Θ⁻¹`,
`W - S - P ⊙ Γ = 0` for some `Γ` with `Γᵢⱼ = sign Θᵢⱼ` where `Θᵢⱼ ≠ 0` and `Γᵢⱼ ∈ [-1, 1]` where
`Θᵢⱼ = 0`.
