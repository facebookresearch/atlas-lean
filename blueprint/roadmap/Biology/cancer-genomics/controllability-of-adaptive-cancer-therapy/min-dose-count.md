# Number of minimal doses in the hypofractionated schedule

`K = ⌊(N φ₀ d_max - γ_OAR) / (φ₀ d_max - φ₀ d_min)⌋`, where `φ₀ r = α₀ δ r + β₀ δ² r²`. The floor is
`Nat.floor`, which is `0` when the quotient is negative.

## Sources

- Fernández and Fernández, arXiv:2102.08237, (25)–(26).
