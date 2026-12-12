# Output of a non-ideal relay

For thresholds `α < β`, an initial state `r₀` and an input
`u`, `IsOn α β r₀ u t` says that the output is on at time `t`: either there is a time
`t₁ ∈ [0, t]` with `β ≤ u t₁` such that `α < u τ` for all `τ ∈ (t₁, t]`, or `r₀ = true` and
`α < u τ` for all `τ ∈ [0, t]`.

## Sources

- Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7).
