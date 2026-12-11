# Mean count of a read type

For a pair of parity `b` and calls `ab`,
`blockRate p c n b ab = perPairRate c n · w` where `w = (1 - θ)/2` if `ab.1 ⊕ ab.2 = b` and
`w = θ / 2` otherwise (`θ = theta p`, `w` clipped at `0`).

## Sources

- G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput mate-pair reads*, arXiv:1502.01975 (2015), Section III, Eqs. (1) and (3).
