# Generator of the SLFV lineage pair on a habitat

As `pairGenerator`, with event centres
restricted to a habitat `A ⊆ ℝ²` (events at rate `λ` per unit area of `A`):
`L_A f(x, y) = λ ∫_A [p(x,z)(1 - p(y,z)) (∫ f(w, y) parent_z(dw) - f(x, y))`
`  + (1 - p(x,z)) p(y,z) (∫ f(x, w) parent_z(dw) - f(x, y))`
`  + p(x,z) p(y,z) (f(∂) - f(x, y))] dz`, and `L_A f(∂) = 0`.

## Sources

- J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 2, Eqs. (4)–(10).
