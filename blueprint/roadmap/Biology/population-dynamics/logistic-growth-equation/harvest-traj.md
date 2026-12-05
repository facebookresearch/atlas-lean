# Harvested logistic trajectory

The solution trajectory of the logistic model with a
linear sink (harvesting), `dC/dt = λC(1 - C/K) - dC` with `C(0) = C₀`, as the explicit
logistic solution (`MathlibExt.Biology.Dynamics.Logistic.logistic`) with effective rate
`Λ = λ - d` and effective carrying capacity `κ = KΛ/λ`.
