# The Press–Dyson payoff on primitive chains

If `p₁, p₂ ∈ [0, 1]⁴` and the outcome
chain `M(p₁, p₂)` (`markovMatrix`) is primitive, then for its stationary distribution `v`
(`IsStationary`: `v M(p₁, p₂) = v`, `v ≥ 0`, `∑ v = 1`) the ratio
`D(p₁, p₂, Π_i) / D(p₁, p₂, 1)` that is player `i`'s payoff (`payoff`) equals `v · Π_i`, with
`Π₁ = (b - c, -c, b, 0)` and `Π₂ = (b - c, b, -c, 0)`.

## Sources

- Schmid, Hilbe, Chatterjee and Nowak (2022), Methods, Eqs. (13)–(16), with the second row of the determinant (16) corrected to begin with `p_CD q_DC`.
