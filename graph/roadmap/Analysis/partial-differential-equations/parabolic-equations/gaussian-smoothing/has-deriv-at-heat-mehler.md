# Derivative of Gaussian smoothing along the Mehler curve

Let `f : V → ℝ` be smooth with
every iterated derivative bounded (`BddSmooth f`), `δ > 0`, `y, v : V` and `0 < θ₀ < 1`. Then
`θ ↦ heat (δ (1 - θ²)) f (y + θ v)` has derivative
`heat (δ (1 - θ₀²)) (∂ᵥ f) (y + θ₀ v) - δ θ₀ · heat (δ (1 - θ₀²)) (Δ f) (y + θ₀ v)` at `θ₀`, where
`∂ᵥ f z = fderiv ℝ f z v`.

## Sources

- derived here.
