# Tri Inf Value

The map `u ↦ u / (1 - u)` on all reals. On `[0, 1)` it is a quantile function of `TRI(∞)`:
it is increasing from `0` to `∞` there, and `triangularInfLaw` is the image of the uniform law on
`[0, 1)` under it. At `u = 1` Lean's division gives `0`, which is not a quantile.
