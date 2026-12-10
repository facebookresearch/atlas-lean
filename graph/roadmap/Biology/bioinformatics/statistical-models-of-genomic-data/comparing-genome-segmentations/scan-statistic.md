# Scan statistic for a boundary

For counts `x`, a block size `n`, a boundary `m` and a
null variance `σ2`, with `a = |A₀,₁|`, `a' = |A₀,₁ ∪ R|`, `N = |A|`, `S₁ = S_{A₁}`,
`T = S_{A₁ ∪ R} = S_{A₁} + S_R` and `S = S_A`,
`scanStatistic x n m σ2 = (1 / (2σ2)) (C₁ + C₂)` with
`C₁ = (S₁ - (a/a') T)² / (a (1 - a/a'))` and `C₂ = (T - (a'/N) S)² / (a' (1 - a'/N))`, with
division by `0` read as `0`.

## Sources

- H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods, "Generalized likelihood-ratio test for change-points", Theorem 1, display (1).
