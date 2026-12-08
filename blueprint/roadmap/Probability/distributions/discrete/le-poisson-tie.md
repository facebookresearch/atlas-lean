# Lower bound for a tie of two Poisson counts

For independent `X ~ Po(a)` and
`Y ~ Po(b)`, `P(X = Y) ≥ exp (-(√a - √b)²) / (e⁴ (√(a b) + 1))`. The bound comes from the single
atom `X = Y = ⌊√(a b)⌋` and Stirling's bound on the factorial.

## Sources

- G. M. Kamath, E. Şaşoğlu, D. Tse, *Optimal haplotype assembly from high-throughput mate-pair reads*, arXiv:1502.01975 (2015), Appendix A (Poisson races), Eq. (35); the constant factor here differs from that display.
