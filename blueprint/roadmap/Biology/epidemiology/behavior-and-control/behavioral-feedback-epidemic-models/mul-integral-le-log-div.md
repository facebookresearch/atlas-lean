# Lower bound on the final size from the initial infectives

Let `(S, I, R, D, ρ)` solve the
model (`IsSolution β r d P m S I R D ρ`) with `P` and `m` continuous, `β ≥ 0`, `S(0) > 0`,
`I(0) > 0` and `ρ(0) ≤ 1`, let `S(t) → S_f` as `t → ∞`, and let `k > 0` with `P(m(I(t))) ≥ k` for
every `t ≥ 0`. Then `1 - ρ` is integrable on `(0, ∞)` and
`β I(0) ∫₀^∞ (1 - ρ(t)) dt ≤ log (S(0) / S_f)`.

## Sources

- S. Ghosh, M. Banerjee and V. Volpert, *An age-distributed immuno-epidemiological model with information-based vaccination decision*, arXiv:2404.00365v1 (2024), Section 4.1, (4.7), and Section 3.2, Lemma 1 and its proof (the cohort bound under (2.10)).
