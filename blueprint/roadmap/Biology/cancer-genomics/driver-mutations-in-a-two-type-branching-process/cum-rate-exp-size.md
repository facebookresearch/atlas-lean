# Time change for an exponentially declining population size (Section 3)

For `0 < γ` and
`0 < N`, the population size `N(s) = N e^{-γ s}` (`N * expGrowthSize γ s`) has the cumulative
coalescence intensity `cumRate N(·) t = ∫_0^t N(s)⁻¹ ds = (e^{γ t} - 1) / (N γ)` for every real
`t`; at `t = γ⁻¹ log N` this is `(N - 1) / (N γ)`, and `(N - 1) / (N γ) < 1 / γ`.

## Sources

- R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 3, after Theorem 8 (the interval `[0, γ⁻¹ log N)` is mapped to an interval of length `(N - 1) / (N γ) < 1 / γ`).
