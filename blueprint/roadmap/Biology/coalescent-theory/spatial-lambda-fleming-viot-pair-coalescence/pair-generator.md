# Generator of the Gaussian SLFV lineage pair

Backwards in time, events centred at `z`
arrive at rate `λ dz`. Each lineage is hit independently, the one at `x` with probability
`p(x, z)`. If exactly one lineage is hit, it jumps to a parental location drawn from
`parent z`; if both are hit, they merge (move to the cemetery state). So, for `f` on pair
states,
`L f(x, y) = λ ∫ [p(x,z)(1 - p(y,z)) (∫ f(w, y) parent_z(dw) - f(x, y))`
`  + (1 - p(x,z)) p(y,z) (∫ f(x, w) parent_z(dw) - f(x, y))`
`  + p(x,z) p(y,z) (f(∂) - f(x, y))] dz`, and `L f(∂) = 0`. With `parent = gaussianParentLaw θ`
the parental location has the Gaussian density of mean `z` and covariance `θ² I`.

## Sources

- J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 2 (backward lineage dynamics), Eqs. (11)–(15).
