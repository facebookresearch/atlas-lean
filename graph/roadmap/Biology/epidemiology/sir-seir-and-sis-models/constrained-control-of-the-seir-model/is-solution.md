# Trajectory of the controlled SEIR model

`(S, E, I)` solves `S' = -β S I`,
`E' = β S I - η E`, `I' = η E - γ I` on `[0, ∞)` in the Carathéodory sense: `S`, `E` and `I`
are continuous on `[0, ∞)` and, for every `t ≥ 0`,
`S(t) = S(0) - ∫₀ᵗ β S I`, `E(t) = E(0) + ∫₀ᵗ (β S I - η E)` and
`I(t) = I(0) + ∫₀ᵗ (η E - γ I)`. No initial condition is imposed.

## Sources

- Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.1, (2) and the locally absolutely continuous solutions described after it.
