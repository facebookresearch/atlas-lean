# Log-ratio along one phase of the two-patch model

For reals `m`, `u`, `s` and `v`,
`logRatioFlow m u s v = (1/2) log (y₁ / y₂)` for `(y₁, y₂) = phaseFlow 0 m u s (eᵛ, e⁻ᵛ)`, with
`x / 0` read as `0`, `log x` read as `log |x|` for `x < 0`, and `log 0` read as `0`.

Benaïm, Lobry, Sari and Strickler use the variables `U = (1/2) log (x₁ x₂)` and
`V = (1/2) log (x₁ / x₂)` (their equation (9)) and write, for `m ≥ 0`, `φ⁺_s(v)` and `φ⁻_s(v)`
for the solutions at time `s ≥ 0` of `V' = 1 - m sinh (2V)` and of `V' = -1 - m sinh (2V)` from
`V(0) = v` (their equations (18) and (19)).

## Sources

- Benaïm, Lobry, Sari and Strickler (2023), Sections 2.2 and 2.3.2.
