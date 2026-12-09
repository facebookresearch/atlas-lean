# Vector field of the attitude-switching SIR model

On states indexed by
`Fin 2 ⊕ Fin 4`, read as `(I_P, I_U | S_P, S_U, R_P, R_U)`, with `I = I_P + I_U`:
`I_P' = β S_P I - (γ + μ) I_P`, `I_U' = β S_U I - (γ + μ) I_U`,
`S_P' = -β S_P I - (φ + μ + Ψ(I)) S_P + Ω(I) S_U`,
`S_U' = μ - β S_U I - (μ + Ω(I)) S_U + Ψ(I) S_P + θ R_U`,
`R_P' = γ I_P + φ S_P - (μ + Ψ(I)) R_P + Ω(I) R_U` and
`R_U' = γ I_U - (θ + μ + Ω(I)) R_U + Ψ(I) R_P`.

## Sources

- Jiang et al., arXiv:2405.03931v2 (2024), Section 2.1, Eq. (1).
