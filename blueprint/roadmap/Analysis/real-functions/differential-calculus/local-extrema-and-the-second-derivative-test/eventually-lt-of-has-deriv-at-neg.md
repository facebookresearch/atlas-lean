# Negative derivative at a point: `f` is above `f x₀` just left and below it just right

If
`f : ℝ → ℝ` has derivative `f' < 0` at `x₀`, then `f x < f x₀` for every `x > x₀` close enough to
`x₀`, and `f x₀ < f x` for every `x < x₀` close enough to `x₀`.

## Sources

- derived here from `eventually_lt_of_hasDerivAt_pos` applied to `-f`.
