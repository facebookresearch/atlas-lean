# Theta Method uniform Grid iff

For an additive commutative monoid `E` with an ℝ-module structure and a field `f : ℝ → E → E`,
the initialized θ-steps on a uniform grid are equivalent to the recurrence
`u (n + 1) = u n + h ((1 - θ) f(tₙ, u n) + θ f(tₙ₊₁, u (n + 1)))` for `n < N` at mesh times
`tₙ = t₀ + n * h` and `tₙ₊₁ = t₀ + (n + 1) * h`, with `h = (tEnd - t₀) / N`. Both sides prescribe
`u 0 = y₀` and a condition for each `n : Fin N`. Unlike the classical method, the equivalence does
not require `θ ∈ [0, 1]`, `t₀ < tEnd` or `0 < N`; when `N = 0` there are no steps.

## Sources

- Süli, *Numerical Solution of Ordinary Differential Equations*, §2.1, (16), for the scalar recurrence. The real-module equivalence, including `N = 0`, is derived here.
