# Vaccinating ESS-AS of the premature-vaccine game for a large response coefficient

Let
the rates satisfy `λ > 0`, `r, d ≥ 0`, `b > d`, `ν > 0` and `d_e = 0`, and the costs
`c_{v_2}, c̄_{v_2} > 0`. Let `s` be a continuous shape and `π(β)` the policy with the response
`q = min {β s, 1}` (`response s β`). Write `ρ = λ / (r + b + d_e)`, `μ = b / ν`,
`(θ_E, ψ_E) = (1 - 1 / ρ - 1 / (μ ρ), 1 / (μ ρ))` and `h` for the vaccination incentive
`h(θ, ψ) = c_{v_1} + min {c̄_{v_2}, c_{v_2} / ψ} - p_I(θ) (c_{I_1} + c_{I_2} d_e θ)` of `utility`,
with `p_I(θ) = λ θ / (λ θ + ν)` and `c_{v_2} / 0` read as `∞`. If `μ ρ > μ + 1`,
`h(θ_E, ψ_E) < 0` and `β s(θ_E, ψ_E) > 1`, then `π(β)` is an ESS-AS (`IsESSAS`) at a state
whose infected and vaccinated fractions are `(θ_E, ψ_E)`.

## Sources

- V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Section 5, the remarks after Theorem 5, for `ρ > 1` and `h_m < 0` and the shapes `s = ψ`, `ψ (1 - ψ)` and `θ ψ` of its families `F_C`, `F_R` and `V_{FC}^1`, with the thresholds `β > μ ρ`, `β > (μ ρ)² / (μ ρ - 1)` and `β > (μ ρ)² / (μ ρ - 1 - μ)`, which are `β s(θ_E, ψ_E) > 1` for these shapes. Not stated in the cited source: the statement for other shapes and without the condition `h_m < 0` (`ρ > 1` follows from `μ ρ > μ + 1`).
