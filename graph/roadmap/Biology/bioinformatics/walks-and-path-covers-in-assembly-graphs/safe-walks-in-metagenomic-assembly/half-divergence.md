# Relative entropy of a fair coin from a `θ`-coin

`halfDivergence θ = (1/2) log ((1/2) / θ) + (1/2) log ((1/2) / (1 - θ))`, the relative entropy
`D(1/2 ‖ θ)` in nats of a fair coin from a `θ`-coin for `0 < θ < 1` (Lean's `log 0 = 0` and
`x / 0 = 0` give junk values outside).

## Sources

- G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput mate-pair reads*, arXiv:1502.01975 (2015), Section III, Eq. (2).
