# Prior law of residual over-dispersion

For a natural number `η` of degrees of freedom
(the argument of `studentTMeasure`; non-integer `η` is not covered) and scale parameter
`σ² ≥ 0`, `t_η(0, σ²)` is the law of `σ T` with `T` Student's `t` with `η` degrees of freedom:
the image of `studentTMeasure η` under `t ↦ √σ² t`. It is a probability law for an integer
`η ≥ 1` (the default is `η = 5`); for `η = 0` it is the zero measure, and for `σ² = 0` the point
mass at `0` when `η ≥ 1`.
