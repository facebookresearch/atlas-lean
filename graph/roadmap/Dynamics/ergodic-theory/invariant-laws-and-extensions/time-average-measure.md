# Time-average measure of a curve

For `γ : ℝ → X` and reals `a, b`, the measure
`(ENNReal.ofReal (b - a))⁻¹ • γ_* (Lebesgue measure restricted to (a, b])` on `X`: the
pushforward by `γ` of Lebesgue measure on `(a, b]`, divided by `b - a` in `ℝ≥0∞`, where
`(ENNReal.ofReal 0)⁻¹ = ∞`. As for every `Measure.map`, the pushforward is the zero measure when
`γ` is not almost everywhere measurable.

## Sources

- J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Appendix A, proof of Lemma 2 (the empirical measures `η_t^±` of a trajectory).
