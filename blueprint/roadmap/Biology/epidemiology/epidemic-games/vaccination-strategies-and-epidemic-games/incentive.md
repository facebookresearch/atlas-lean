# Net cost of vaccinating in the vaccination game with dynamic vaccine availability

When `k`
of the `M` influencers are vaccinated, the net cost of vaccinating at the infected and vaccinated
fractions `θ` and `ψ` is

`h(θ, ψ) = c_{v_1} + (1 - k / M) min {c̄_{v_2}, c_{v_2} / ψ} - i_p(θ, ψ) c_i - c_f(k)`,

with `i_p(θ, ψ) = λ θ / (λ θ + ν_b + ν_e ψ)`, `c_{v_2} / 0` read as `∞` (so the minimum is
`c̄_{v_2}` at `ψ = 0`), and division by zero giving `0`. The definition takes any real `θ` and
`ψ` and any natural number `k`.

## Sources

- V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and public", arXiv:2304.02380v2 (2023), Section 3, Eq. (4), and Eq. (6) for the value `c̄_{v_2}` of the minimum at `ψ = 0`. Standard; not stated in the cited source: the convention for division by zero.
