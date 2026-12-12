# Oscillation estimate for a periodic modulation

Let `T > 0`, let `b` be measurable and
`T`-periodic with `b s ∈ [lo, hi]` for every `s`, and let `t ≥ 0`. If `φ : ℝ → E` is continuous
on `[0, t]` with `‖φ s‖ ≤ Φ` and `‖φ s - φ r‖ ≤ Λ |s - r|` for all `s, r ∈ [0, t]`, then
`‖∫₀ᵗ (b s - periodMean T b) • φ s ds‖ ≤ (hi - lo) * (Φ + Λ * t) * T`.

## Sources

- Bin et al., PLoS Comput. Biol. 17 (2021) e1008604, doi:10.1371/journal.pcbi.1008604, Methods, proof of Theorem 1 (the oscillating term and Eq. (15)).
