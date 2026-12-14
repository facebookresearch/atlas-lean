# State–activity law of an agent in the presymptomatic-spread epidemic mean-field game

For agent parameters `m` and an infectious-activity process `β`, the state weights `ρ t x` and
activity weights `μ t x` on the states `x ∈ {s, a, i, r, d}` form a state–activity law when, for
`t ≥ 0`, `0 ≤ μ t x ≤ ρ t x`, each `t ↦ ρ t x` is continuous on `[0, ∞)`, each `t ↦ μ t x` is
measurable, and the forward equations hold in integrated form, with `ν = η ρ(s) + λ^{SA} β μ(s)`:
`ρ_t(s) = ρ_0(s) - ∫₀ᵗ ν`, `ρ_t(a) = ρ_0(a) + ∫₀ᵗ (ν - (λ^{AI} + λ^{AR}) ρ(a))`,
`ρ_t(i) = ρ_0(i) + ∫₀ᵗ (λ^{AI} ρ(a) - (λ^{IR} + λ^{ID}) ρ(i))`,
`ρ_t(r) = ρ_0(r) + ∫₀ᵗ (λ^{AR} ρ(a) + λ^{IR} ρ(i))` and `ρ_t(d) = ρ_0(d) + ∫₀ᵗ λ^{ID} ρ(i)`.
The definition takes any real data, and an interval integral of a non-integrable function is `0`.

## Sources

- Olmez et al., arXiv:2111.10422v1, Section II.B, equations (2a)–(2b) (the case `η = 0`, `λ^{AR} = 0`), with the transition graph of Fig. 1 and the notation of (1a)–(1b); Olmez et al., arXiv:2206.02222v1, Section V, equations (6a)–(6b) and Fig. 1(a).
