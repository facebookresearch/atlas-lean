# The surviving fraction is at least the root `x*`

**The surviving fraction is at least the root `x*`.** Let `(S, I, R, D, ρ)` solve the model
(`IsSolution β r d P m S I R D ρ`) with `P` and `m` continuous, `β > 0`, `S(0) > 0`, `I(0) > 0`
and `ρ(0) < 1`, let `S(t) → S_f` as `t → ∞`, and let `k > 0` with `P(m(I(t))) ≥ k` for every
`t ≥ 0`. With `Λ = β (1 - ρ(0)) S(0) / k`, `ι = I(0) / S(0)` and
`x* = Real.logAffineRoot Λ (1 + ι)`, the unique zero in `(0, 1)` of `x ↦ -log x - Λ (1 + ι - x)`,
the surviving fraction satisfies `S_f / S(0) ≥ x*`, so the attack ratio `1 - S_f / S(0)` is at
most `1 - x*`.

## Sources

- S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, the final-size estimate (4.12) with `x = S_f / S_0` and `Λ = β (1 - ρ_0) S_0 / k`, and the root `x*` after (4.13).
