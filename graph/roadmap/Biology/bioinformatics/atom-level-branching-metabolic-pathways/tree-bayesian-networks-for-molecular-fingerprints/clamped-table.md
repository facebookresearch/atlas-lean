# Clamped pair table of a fingerprint tree network

For reals `p`, `p'` and `c`, the clamped
table is the function `Bool → Bool → ℝ` with entries
`q₁₁ = max (max 0 (p + p' - 1)) (min (min p p') (c + p * p'))`, `q₁₀ = p - q₁₁`, `q₀₁ = p' - q₁₁`
and `q₀₀ = 1 - (q₁₁ + q₁₀ + q₀₁)`: `clampedTable p p' c a b` is `q_{ab}`, with `true` for `1` and
`false` for `0`.

## Sources

- M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric metabolite identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340, Section 3, Eqs. (4) and (6).
