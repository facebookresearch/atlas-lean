# Input apply

For real parameters with `μ > 0`, `τ₀ = offset ≥ 0` and `h ≥ τ₀ + 2`, let `S : ℝ → ℝ` be
continuous and `φ` a continuous history on `[-h,0] × [-1,1]`. At every `x ∈ [-1,1]` the input is
$\alpha\int_{-1}^{1}\eta e^{-\mu|x-y|}S(\varphi(-\tau_0-|x-y|,y))\,dy$.
Here `α` and `η` are arbitrary real numbers; `IccExtend` only extends the integrand outside the
integration interval.
