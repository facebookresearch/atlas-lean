# Restricted Log Series

For a prime `p` and `c ∈ W(𝓞_ℂ_[p]♭)`, the series `Σ_{n ≥ 1} (-1)^(n+1) (n-1)! cⁿ Xⁿ` over
`W(𝓞_ℂ_[p]♭)`. Its divided-power series `Σ_{n ≥ 1} (-1)^(n+1) (n-1)! cⁿ Xⁿ/n!` is
`Σ_{n ≥ 1} (-1)^(n+1) (c X)ⁿ/n = log (1 + c X)`. It is restricted
(`PadicComplexInt.restrictedLogSeries_mem`), and if `c ξ = [ε] - 1` its value at `ξ` in `B_dR^+` is
`log [ε]` (`PadicComplexInt.evalBDeRhamPlus_restrictedLogSeries`).
