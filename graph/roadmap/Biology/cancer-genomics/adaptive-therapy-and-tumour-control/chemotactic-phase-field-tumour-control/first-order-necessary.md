# First-order necessary optimality condition for chemotactic tumour control

Under
`Model.Assumptions` and (C1)–(C3), if `ū ∈ U_ad` with strong solution `(μ̄, φ̄, σ̄)` minimizes the
cost over `U_ad` and `(p, q, r)` solves the adjoint system, then, with `d = (-𝕙(φ̄) p, r)`,
`∫_Q (d + b₀ ū) · (u - ū) ≥ 0` for every `u ∈ U_ad`. By
`Model.satisfiesFirstOrderCondition_iff`, `ū` is then the projection of `-b₀⁻¹ d` onto `U_ad`.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Theorems 5.1 and 5.4, (5.3) and (5.9).
