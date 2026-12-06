# Te VIMscaled

The scaled share `Ψ_s` of effect heterogeneity explained by `X_s` beyond
`X_{-s}`: `none` when `Var[τ(X)] = 0`, since the source leaves `Ψ_s` undefined
for a treatment effect constant in `X`, and otherwise
`some (Θ_s / Var[τ(X)])`. The unscaled `Θ_s` needs no such restriction. `Var` is the
`ProbabilityTheory.variance`, which is `0` for a random variable that is not square
integrable, so `none` is also returned then.
