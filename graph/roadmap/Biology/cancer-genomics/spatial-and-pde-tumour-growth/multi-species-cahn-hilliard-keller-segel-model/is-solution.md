# Solution with norm bound `K`

`S` solves the variational equations (`SolvesSystem`) for
the control `u`, with `S.φ ∈ 𝒴₁` (initial value `φ₀`) and `φ ∈ D(F)` a.e. in `Q`, `S.μ ∈ 𝒴₂`,
`S.a ∈ 𝒴₃` (initial value `a₀`) and `a > 0` a.e. in `Q`, `S.n ∈ 𝒴₄` (initial value `n₀`) and
`S.σ ∈ 𝒴₄` (initial value `σ₀`) with `0 ≤ σ ≤ 1` a.e. in `Q`, each class with norm bound `K`
(`CylField.InY1`, …, `CylField.InY4`). With `K = ⊤` every clause `… ≤ K` holds, and the
other clauses (membership in `L^p`, finiteness of `linfL2Norm`, continuity on `Q̄`) remain.

## Sources

- P. Colli, G. Gilardi, A. Signori, J. Sprekels, arXiv:2407.18162v1 (2024), (2.17)–(2.27), (2.29) and (2.30).
