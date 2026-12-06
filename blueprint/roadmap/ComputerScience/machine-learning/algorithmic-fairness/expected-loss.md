# Expected loss of a classifier

For a loss `L : V → O → ℝ` and a classifier
`M : V → O → ℝ` on finite sets, the expected loss with the individual `x` uniform on `V` and the
outcome `a` drawn from `M x` is `(card V)⁻¹ * ∑ x, ∑ a, M x a * L x a`, the objective
`E_{x ∼ V} E_{a ∼ μ_x} L(x, a)` of Dwork et al. (2012), Figure 1, equation (2). The average is
uniform; for empty `V` the value is the totalization `0`, since `(0 : ℝ)⁻¹ = 0`.
