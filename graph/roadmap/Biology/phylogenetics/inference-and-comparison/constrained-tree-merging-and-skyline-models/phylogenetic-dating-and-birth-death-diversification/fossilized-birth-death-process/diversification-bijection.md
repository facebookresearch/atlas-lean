# Fossilized birth–death diversification parameterization, Eq. (2)

For `λ > μ > 0` and `ψ ≥ 0`, the map
`(λ, μ, ψ) ↦ (d, ν, s)` with `d = λ - μ`, `ν = μ / λ` and
`s = ψ / (μ + ψ)` is a bijection onto
`(0, ∞) × (0, 1) × [0, 1)`, with inverse
`λ = d / (1 - ν)`, `μ = ν * d / (1 - ν)` and `ψ = s * μ / (1 - s)`.
Moreover, for `μ > 0` and `ψ ≥ 0`, `s` equals the integral
`∫ t in Set.Ioi 0, ψ * Real.exp (-(μ + ψ) * t)`.

## Sources

- A. Gavryushkina, T. A. Heath, D. T. Ksepka, T. Stadler, D. Welch, A. J. Drummond, "Bayesian total-evidence dating reveals the recent crown radiation of penguins", Systematic Biology (2017), Methods, "Modeling the Speciation Process", Eq. (2), which defines `d`, `ν` and `s`, https://doi.org/10.1093/sysbio/syw060. The source does not prove the bijection, its inverse or the integral identity.
