# Gaussian-field limit of the maximal scan statistic

Let `P` be a probability measure and
`0 < δ < 1/2`. Let `X (i, j)`, `(i, j) ∈ ℕ × ℕ`, be measurable, independent real counts, each
distributed as `X (1, 1)`, with `X (1, 1)` square integrable and of positive variance `σ₀²`, and
let the minimal domain sizes `ξ n` satisfy `ξ n / n → δ`. Let `W` be a random set function under
a probability measure `P'` such that `(W D)`, over measurable `D ⊆ B`, is a Gaussian process with
mean `0` and covariance `Cov(W D, W D') = |D ∩ D'|`, and such that `s ↦ W Ã₁(s)` and
`s ↦ W (Ã₁(s) ∪ R̃(s))` are continuous on `[0, 1]` for every outcome. Then the maximum `Z̃` of
`Z_m` over `ξ n < m ≤ n - ξ n`, with null variance `σ₀²`, converges in distribution to
`sup_{δ < s < 1 - δ} g_s`, where `g_s = limitScan W s`.

## Sources

- H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods, "Generalized likelihood-ratio test for change-points", Definition 1 with display (2) and Theorem 2, display of `g_δ`.
