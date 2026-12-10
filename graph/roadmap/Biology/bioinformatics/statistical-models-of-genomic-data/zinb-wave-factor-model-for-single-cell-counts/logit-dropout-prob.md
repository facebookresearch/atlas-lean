# Logit of the dropout probability

For all real `γ₀`, `γ₁` and every count `x`, the log-odds
of a dropout are linear in the count: `log (p(x) / (1 - p(x))) = γ₀ + γ₁ x` with
`p(x) = σ(γ₀ + γ₁ x)`.
