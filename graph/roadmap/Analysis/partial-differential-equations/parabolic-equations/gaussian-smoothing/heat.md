# Gaussian smoothing

For `s : ℝ`, `f : V → E` and `x : V`,
`heat s f x = ∫ f (x + √s • w) ∂(stdGaussian V)(w)`, the expectation of `f (x + √s W)` for a
standard Gaussian vector `W`. For `s ≥ 0` this averages `f` against the Gaussian of mean `x` and
covariance `s · I`; since `√s = 0` for `s ≤ 0`, there it gives `f x` when `E` is complete.

## Sources

- derived here.
