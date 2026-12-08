# Fixation formula of the pairwise comparison process

For an imitation function `f`, a
selection intensity `β`, a population size `N` and a payoff advantage `Δ`,
`ρ = 1 / S(N)`, where `S(N) = ∑_{k=0}^{N-1} ∏_{m=1}^{k} T⁻(m) / T⁺(m)` is the scale function
`MathlibExt.Probability.BirthDeathChain.scale` of the birth–death chain with up-step weights
`T⁺ = upStep f β N Δ` and down-step weights `T⁻ = downStep f β N Δ`; the empty product is `1`,
so for `N ≥ 1`, `ρ = 1 / (1 + ∑_{k=1}^{N-1} ∏_{m=1}^{k} T⁻(m) / T⁺(m))`, and at `N = 0`,
`S(0) = 0` and `ρ = 0`. The definition accepts any real `β`, any `Δ` and any function `f`, with
`x / 0` read as `0`.

## Sources

- B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Supporting Information, Section 2, Eq. (4).
