# Regression prior as a hierarchical prior

For a measurable trend `f`, `s_μ² ≥ 0`, a
natural number `η` of degrees of freedom and `σ² ≥ 0`, the joint prior of `(μ, δ)` built from
`log δ = f(μ) + ε` with independent `μ ∼ log-N(0, s_μ²)` and `ε ∼ t_η(0, σ²)` equals the
composition `μ ∼ log-N(0, s_μ²)`, `δ ∣ μ ∼ log-t_η(f(μ), σ²)`.
