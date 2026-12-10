# The divided differences at the base point are the Taylor coefficients

Let `f : ℂ → ℂ` and
`a ∈ ℂ`, and let `f₀ = f` and `fₙ₊₁ = dslope fₙ a`, so that `fₙ₊₁(z) = (fₙ(z) - fₙ(a))/(z - a)` for
`z ≠ a`, `fₙ₊₁(a) = fₙ'(a)`, and `fₙ = (swap dslope a)^[n] f`. If `f` is analytic at `a`, then
`fₖ(a) = f⁽ᵏ⁾(a)/k!`, the `k`-th Taylor coefficient of `f` at `a`, for every `k`.
