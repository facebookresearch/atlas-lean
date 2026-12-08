# Log–affine gap

For real numbers `Λ`, `c` and `x`,
`logAffineGap Λ c x = -log x - Λ (c - x)`. Lean's logarithm takes `log x = log |x|` and
`log 0 = 0`, so the gap is meant for `x > 0`.

## Sources

- S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the final-size estimate (4.12) with `x = S_f / S_0` and `Λ = β (1 - ρ_0) S_0 / k`, as after (4.12).
