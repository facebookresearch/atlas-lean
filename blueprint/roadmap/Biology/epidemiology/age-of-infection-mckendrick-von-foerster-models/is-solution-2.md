# Logistic delay epidemic equation

`F` solves the logistic delay epidemic equation of
Sauer (2025, eqs. (3.1)–(3.2)), `F'(t) = F(t) {β [1 - F(t)] - γ F(t - τ)}`, with history `Φ` on
`[-τ, 0]`: `F = Φ` on `[-τ, 0]`, `F` is continuous on `[-τ, ∞)`, and at every `t ≥ 0` the right
derivative of `F` is `F(t) {β [1 - F(t)] - γ F(t - τ)}`. Here `F` is the infected fraction, `β` the
infection rate, `γ` the recovery rate and `τ` the infectious period; the intended domain is
`β, γ, τ > 0`.

## Sources

- N. Sauer, "Epidemics: towards understanding undulation and decay", Afrika Matematika 36 (2025), 100, doi:10.1007/s13370-025-01318-5 (arXiv:2206.03133).
