# Joint regression prior of mean and over-dispersion

For a trend `f`,
log-variance `s_μ² ≥ 0`, a natural number `η` of degrees of freedom and scale `σ² ≥ 0`, the joint
prior of `(μ, δ)` is the law of `(μ, exp(f(μ) + ε))` for independent `μ ∼ log-N(0, s_μ²)` and
`ε ∼ t_η(0, σ²)`, so that `log δ = f(μ) + ε`. It is a probability law for an integer `η ≥ 1`.
