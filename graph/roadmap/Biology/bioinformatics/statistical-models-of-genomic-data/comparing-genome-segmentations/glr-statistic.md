# Generalized likelihood-ratio statistic for a boundary

For a size `r`, counts `x`, a
block size `n` and a boundary `m`, with `P(N, S) = nbProfileLogLik r N S`,
`glrStatistic r x n m = P(|A₀,₁|, S_{A₁}) + P(|A₁,₂|, S_{A₂}) + P(|R|, S_R) - P(|A|, S_A)`,
where `P(N, S) = S log ((S / N) / (r + S / N)) + r N log (r / (r + S / N))`, `log 0 = 0` and
division by `0` is `0`.

## Sources

- H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods, "Generalized likelihood-ratio test for change-points", display of `GLR_{NB,m}`.
