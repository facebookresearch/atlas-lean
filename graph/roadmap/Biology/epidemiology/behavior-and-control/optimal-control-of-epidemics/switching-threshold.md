# Switching threshold

For a basic reproduction number `σ₀`, a recovery rate `γ` and an
intervention window `[0, T]`, the threshold at a real time `t` is
`θ(t) = 1 / (σ₀ (1 - e^{-γ (T - t)}))`. When the denominator is `0` (that is, `σ₀ = 0`,
`γ = 0` or `t = T`), the convention `1 / 0 = 0` gives `θ(t) = 0`.

## Sources

- Ketcheson, J. Math. Biol. 83 (2021) 7, Section 3, Theorem 3, Eqs. (21)–(22).
