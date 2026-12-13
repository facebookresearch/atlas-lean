# Full conditional of the group probability

If `λ_j > 0` for every `j`,
`h_{i,j}^{(d)} ≥ 0` for all `d`, `i`, `j`, `a > 0` and `b > 0`, then for origins `Z` and
indicators `E`, the measure `Beta(a, b)` weighted by `γ ↦ ReadData.collapsedJoint λ Z E γ` is
`c · Beta(∑_d E_d + a, D - ∑_d E_d + b)` with
`c = collapsedLik λ Z E · B(a + ∑_d E_d, b + D - ∑_d E_d) / B(a, b)`, so when `c > 0` the
conditional law of `γ` given `Z` and `E` is `Beta(∑_d E_d + a, D - ∑_d E_d + b)`.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, (2.5).
