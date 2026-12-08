# Generator of the non-coalescing lineage pair

The first stage of the source's two-stage
description: the pair moves by the single-lineage jumps of `pairGenerator` only, events hitting
both lineages being discarded, so that every retained event moves exactly one lineage:
`L₀ f(x, y) = λ ∫ [p(x,z)(1 - p(y,z)) (∫ f(w, y) parent_z(dw) - f(x, y))`
`  + (1 - p(x,z)) p(y,z) (∫ f(x, w) parent_z(dw) - f(x, y))] dz`.

## Sources

- J. Wirtz and S. Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", Theoretical Population Biology 146 (2022), 15–28, doi:10.1016/j.tpb.2022.05.002 (arXiv:2109.05833v1), Section 3.2 (first stage), Eqs. (15)–(16).
