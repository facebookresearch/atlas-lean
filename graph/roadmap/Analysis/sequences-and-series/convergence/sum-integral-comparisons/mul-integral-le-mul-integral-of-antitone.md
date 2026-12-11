# Averages of an antitone function decrease with the interval

Let `x₁ ≤ x ≤ x₂` and let
`f : ℝ → ℝ` be antitone on `[x₁, x₂]`. Then
`(x - x₁) ∫_{x₁}^{x₂} f ≤ (x₂ - x₁) ∫_{x₁}^{x} f`; for `x₁ < x` this says that the average of `f`
over `[x₁, x]` is at least its average over `[x₁, x₂]`.

## Sources

- derived here, from `mul_integral_le_mul_integral_of_monotoneOn` applied to `-f`.
