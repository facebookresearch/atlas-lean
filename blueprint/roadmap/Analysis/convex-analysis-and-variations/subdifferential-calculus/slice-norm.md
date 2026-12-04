# Time-slice norm

For `f : β × α → ℝ`, a measure `μ` on `α` and a time `t : β`,
`sliceNorm μ f t = √(∫ f(t, x)² dμ(x))`, the norm of the time slice `f(t, ·)` in `L²(μ)`. When
`x ↦ f(t, x)²` is not integrable the Bochner integral is `0`, so the value is `0`.

## Sources

- P. Colli, A. Signori, J. Sprekels, arXiv:2104.09814 (2021), equation (6.1) (the slice norm `‖u(·, t)‖_{L²(Ω)}`).
