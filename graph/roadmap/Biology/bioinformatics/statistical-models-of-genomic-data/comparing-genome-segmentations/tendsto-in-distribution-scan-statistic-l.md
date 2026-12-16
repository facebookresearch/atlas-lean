# Gaussian-field limit of the scan statistic

Let `P` be a probability measure and
`0 < t < 1`. Let `X (i, j)`, `(i, j) ∈ ℕ × ℕ`, be measurable, independent real counts, each
distributed as `X (1, 1)`, with `X (1, 1)` square integrable and of positive variance `σ₀²`, and
let the boundaries `m n` satisfy `m n / n → t`. Let `W` be a random set function under a
probability measure `P'` such that `(W D)`, over measurable `D ⊆ B`, is a Gaussian process with
mean `0` and covariance `Cov(W D, W D') = |D ∩ D'|`, and such that `s ↦ W Ã₁(s)` and
`s ↦ W (Ã₁(s) ∪ R̃(s))` are continuous on `[0, 1]` for every outcome. Then `Z_{m n}`, with null
variance `σ₀²`, converges in distribution to `g_t = limitScan W t`.

## Sources

- H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods, "Generalized likelihood-ratio test for change-points", Theorem 2, display of `g_t`.
