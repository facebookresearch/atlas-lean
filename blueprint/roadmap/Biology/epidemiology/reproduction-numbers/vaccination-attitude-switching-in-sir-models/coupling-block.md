# Coupling block of the Jacobian at the disease-free state

Rows `(S_P, S_U, R_P, R_U)`,
columns `(I_P, I_U)`; with `S_P⁰, S_U⁰, R_P⁰, R_U⁰` the entries of `dfe p`, `Ψ' = deriv Ψ 0` and
`Ω' = deriv Ω 0`, the rows are `-β S_P⁰ - Ψ' S_P⁰ + Ω' S_U⁰` (both columns),
`-β S_U⁰ - Ω' S_U⁰ + Ψ' S_P⁰` (both columns), `(γ - Ψ' R_P⁰ + Ω' R_U⁰, -Ψ' R_P⁰ + Ω' R_U⁰)`
and `(-Ω' R_U⁰ + Ψ' R_P⁰, γ - Ω' R_U⁰ + Ψ' R_P⁰)`.

## Sources

- Jiang et al., arXiv:2405.03931v2 (2024), Appendix A, Eq. (30) (there in scaled coordinates).
