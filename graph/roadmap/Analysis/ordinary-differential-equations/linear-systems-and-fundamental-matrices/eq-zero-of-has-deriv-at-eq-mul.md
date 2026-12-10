# Vanishing solutions of scalar linear equations

Let `I ⊆ ℝ` be preconnected (an interval
of any kind), let `g : ℝ → ℝ` be continuous on `I`, and let `d : ℝ → ℝ` have derivative
`g t * d t` at every `t ∈ I`. If `d t₀ = 0` for some `t₀ ∈ I`, then `d t = 0` for every
`t ∈ I`.

## Sources

- derived here from Grönwall's inequality as Mathlib states it, `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`, applied on the compact interval between `t₀` and `t`, where `g` is bounded, and to `s ↦ d (-s)` when `t < t₀`.
