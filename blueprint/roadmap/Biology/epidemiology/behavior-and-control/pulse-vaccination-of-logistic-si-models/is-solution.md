# Pulse-vaccination SIR model with distributed delay: solutions

`(S, I)` solves the model
with history on `[-h, 0]`: `S` is continuous on `[-h, 0]`, left-continuous at the pulse times
`(k + 1) τ` and jumps to `(1 - θ) S(kτ)` right after every pulse time `kτ`, `k ≥ 0`
(`IsPulsed`); `I` is continuous on `[-h, ∞)`; and on every interval `(kτ, (k + 1) τ)`,
`S' = μ - incidence - μ S` and `I' = incidence - I`.

## Sources

- S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007 (2007), 64870, Section 1, Eqs. (11) and (12).
