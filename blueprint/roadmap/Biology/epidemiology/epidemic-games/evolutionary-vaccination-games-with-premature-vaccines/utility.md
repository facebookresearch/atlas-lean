# Utility of an agent in the vaccination game with a premature vaccine

The cost
`utility P C q θ ψ = q h(θ, ψ) + p_I(θ) (c_{I_1} + c_{I_2} d_e θ)`, to be minimized, of an agent
that vaccinates with probability `q` at the infected and vaccinated fractions `θ` and `ψ` of a
limit state (the definition takes any real `q`, `θ` and `ψ`), where `p_I(θ) = λ θ / (λ θ + ν)` and
`h(θ, ψ) = c_{v_1} + min {c̄_{v_2}, c_{v_2} / ψ} - p_I(θ) (c_{I_1} + c_{I_2} d_e θ)`, with
`c_{v_2} / 0` read as `∞` (so the minimum is `c̄_{v_2}` at `ψ = 0`) and division by zero giving
`0` in `p_I`.

## Sources

- V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Definition 2, Eq. (2), and Eq. (12) for `p_I` and for the value `c̄_{v_2}` of the minimum at `ψ = 0`. Standard; not stated in the cited source: the convention for division by zero in `p_I`.
