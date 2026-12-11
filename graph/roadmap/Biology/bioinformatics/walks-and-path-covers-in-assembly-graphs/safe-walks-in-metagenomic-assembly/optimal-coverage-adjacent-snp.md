# Optimal coverage for haplotype assembly from adjacent-SNP mate-pairs

For `0 ≤ p ≤ 1`
with `p ≠ 1/2`, the optimal coverage, for every `ε` with `0 < ε < 1` (`IsOptimalCoverage`), is
`1 / (1 - e^{-D(θ)})` with `θ = 2 p (1 - p)` and `D(θ) = D(1/2 ‖ θ)` in nats: written with
`halfDivergence` for `0 < p < 1`, and `1` for `p = 0` and `p = 1`, where `θ = 0`, `D(θ) = ∞`
and `e^{-D(θ)} = 0` (`halfDivergence` has a junk value at `θ = 0`).

## Sources

- G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput mate-pair reads*, arXiv:1502.01975 (2015), Section III, Theorem 3.1.
