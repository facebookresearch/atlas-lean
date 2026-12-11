# The sensitivity is the probability that the infected cell is called

For `N`, `E`, `A`,
`pCell` and `pAmb` with `pAmb = E * A`, a level `f` and independent counts
`B₁ ~ Bin(N - ambientReads N A, pCell)` and `B₂ ~ Bin(ambientReads N A, pAmb)` under `μ`,
`μ {ω | IsInfectedCall N E A f (B₁ ω + B₂ ω)} = sensitivity N A pCell pAmb f`.

## Sources

- D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods, "Estimation of the infection receiver operator characteristic", https://doi.org/10.1016/j.cell.2020.10.002.
