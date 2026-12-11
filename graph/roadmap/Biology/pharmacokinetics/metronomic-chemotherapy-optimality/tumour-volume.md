# Gompertz–Norton–Simon tumour volume

For a growth rate `ξ`, a carrying capacity `θ`, an
initial volume `L₀` and an effect `ρ : ℝ → ℝ`, the value at time `t` of
`θ * exp (log (L₀ / θ) * exp (-(ξ * ∫ s in 0..t, (1 - ρ s))))`, that is
`θ exp (log (L₀ / θ) exp (-ξ ∫₀ᵗ (1 - ρ(s)) ds))`. The integral is the interval integral, which is
`0` when `1 - ρ` is not integrable on the interval, and `log` and `/` follow Lean's conventions
(`log 0 = 0`, `log x = log |x|`, `x / 0 = 0`).

## Sources

- Fernández, Pola and Sáinz-Pardo, Math. Model. Nat. Phenom. 17 (2022), 12; arXiv:2110.07250, Theorem 1, formula (4).
