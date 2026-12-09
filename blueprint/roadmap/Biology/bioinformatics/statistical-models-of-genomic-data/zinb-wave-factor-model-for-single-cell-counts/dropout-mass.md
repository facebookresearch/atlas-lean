# Dropout mass

The series `∑_{x ≥ 1} σ(γ₀ + γ₁ x) f_NB(x; μ, φ)` of the zero mass in
Eq. (1) of the source, with `f_NB(x; μ, φ) = negBinomialReal φ μ x`, written as a sum over `x + 1`
for `x ≥ 0`. It is a `tsum`, so its value is `0` when the series is not summable (Mathlib's
convention).

## Sources

- Song, Chan and Wei, *Nature Communications* **11**, 3274 (2020), Methods, “BUSseq model”, Eq. (1), https://doi.org/10.1038/s41467-020-16905-2, PMCID PMC7330047.
