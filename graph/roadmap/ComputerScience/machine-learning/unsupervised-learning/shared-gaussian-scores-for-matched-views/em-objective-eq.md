# Closed form of the EM objective

Let `Σ = WWᵀ + diag(ψ)`, `A = WᵀΣ⁻¹`, `V = I − AW` and
`M = AX` for the current parameters, and let `W'` and `ψ'` be the loadings and variances of the
candidate `p`. Then the expected criterion is
`−½ [n ∑ᵢ log ψ'ᵢ + ∑ⱼ (∑ᵢ ((X − W'M)ᵢⱼ² + (W'VW'ᵀ)ᵢᵢ)/ψ'ᵢ + ∑ₖ (Mₖⱼ² + Vₖₖ))]`
minus `λ ∑ᵢₖ |W'ᵢₖ|`. The posterior covariance `V` enters once per column, the penalty once.
