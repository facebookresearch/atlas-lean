# Non-ideal relay

For thresholds `α = (α₁, α₂)`, an input `I` and an initial state `ν₀`, the
state at time `t` is `0` if there is `s ∈ [0, t]` with `I s ≤ α₁` and `I τ < α₂` for all
`τ ∈ (s, t]`; it is `1` if there is `s ∈ [0, t]` with `α₂ ≤ I s` and `α₁ < I τ` for all
`τ ∈ (s, t]`; and it is `ν₀` otherwise. In the source the input is continuous and `ν₀ ∈ {0, 1}` is
compatible with `I 0` (`IsCompatible`).

## Sources

- J. Kopfová, P. Nábělková, D. Rachinskii and S. C. Rouf, *Dynamics of SIR model with vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator*, J. Math. Biol. 83 (2021), article 11, eqs. (5)–(8).
