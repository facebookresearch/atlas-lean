# The softmax along a line of scores is locally Lipschitz

For a nonempty finite type `ι`,
vectors `β p₀ : ι → ℝ` and reals `μ, q₀`, there are `K ≥ 0` and `ρ > 0` such that
`s(q) = softmax ((q β + p₀) / μ)` satisfies `‖s(q) - s(q₀)‖ ≤ K |q - q₀|` (sup norm) whenever
`|q - q₀| < ρ`.

## Sources

- derived here (the map `q ↦ s(q)` is continuously differentiable).
