# Vector field of the SVQI model

For a memory value `m` and a state `x = (S, V, Q, I)`
(indices `0, 1, 2, 3`), with isolation rate `q₁ m`, vaccination rate `q₂ m` and return rate
`h = δ / (1 + α m)`: `S' = b - β S I - q₁ m S - q₂ m S - μ S + h Q + ρ V`,
`V' = q₂ m S + λ Q - (ρ + μ) V`, `Q' = q₁ m S - h Q - σ β Q I - (λ + μ) Q` and
`I' = β S I + σ β Q I - (γ + μ) I`.

## Sources

- Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1) with the rates of (A3).
