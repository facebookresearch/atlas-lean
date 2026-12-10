# Site frequency spectrum

For counts `b : Fin s → ℕ` at `s` sites, the empirical
distribution `sampleEmpiricalMeasure x s` of the sequence with `x k = b k` for `k < s` and
`x k = 0` for `k ≥ s`: for `s ≥ 1` the measure `(1/s) ∑_{i < s} δ_{b i}`
(`toMeasure_sampleEmpiricalMeasure`), and for `s = 0` the Dirac mass `δ₀`.

## Sources

- D. Cheek, T. Antal, *Genetic composition of an exponentially growing cell population*, arXiv:1905.12355v3 (2020), Section 4.
