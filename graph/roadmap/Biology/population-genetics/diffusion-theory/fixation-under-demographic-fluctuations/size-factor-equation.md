# The equation of the size factor

**The equation of the size factor** (Czuppon and Traulsen 2018, Eq. (10)): for
`ψ : ℝ → ℝ`, birth rate `β`, death rate `γ`, system size `M`, inverse competition strength
`d` and a point `z`, the right-hand side of

`0 = z + 1 / M + z ((β - γ) d - z) ψ'(z) - 3 / (z M) ((β + γ) d + z) ψ(z)`
`    + z / (2 M) ((β + γ) d + z) ψ''(z)`,

with `ψ'` and `ψ''` the first and second derivatives (`deriv`) and Lean's convention
`t / 0 = 0`.
