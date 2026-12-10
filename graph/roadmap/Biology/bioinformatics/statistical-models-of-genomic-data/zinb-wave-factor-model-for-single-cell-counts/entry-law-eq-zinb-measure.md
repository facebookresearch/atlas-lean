# Constant dropout is zero-inflated negative binomial

For `φ > 0`, `μ ≥ 0`, a real
intercept `γ₀` and log-odds ratio `γ₁ = 0`, the dropout probability is the constant `σ(γ₀)`, and
the observed count law is the zero-inflated negative binomial law with gate `σ(γ₀)`, size `φ` and
mean `μ`: `P(Y = y) = [y = 0] σ(γ₀) + (1 - σ(γ₀)) f_NB(y; μ, φ)`.
