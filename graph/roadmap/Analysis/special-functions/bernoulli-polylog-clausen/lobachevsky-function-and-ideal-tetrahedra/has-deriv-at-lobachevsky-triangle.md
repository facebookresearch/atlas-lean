# Has Deriv At lobachevsky Triangle

The derivative of the signed Lobachevsky triangle function in its third vertex along a curve.
Let `x : ℝ → ℂ` have derivative `v` at `t`, with `MathlibExt.Complex.signedArea2 p q (x t) ≠ 0`
(`p`, `q` and `x t` not collinear). Then `s ↦ lobachevskyTriangle p q (x s)` has derivative
`Im (v / (x t - p)) (log |q - p| - log |x t - q|)`
`- Im (v / (x t - q)) (log |q - p| - log |x t - p|)` at `t`.
