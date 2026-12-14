# Joint law of the three-stage gamma–Poisson model

For subject-level dispersion `α`,
expression level `q`, cell-level dispersion `σ` and size factors `s` of `C` cells, the measure
`(subjectLaw α q ⊗ₘ cellKernel σ C) ⊗ₘ countKernel s` on triples `((θ, λ), K)`, the last kernel
reading only `λ`: `θ` is drawn from `subjectLaw α q`, then the cell-level expressions `λ` from
`cellKernel σ C θ`, then the counts `K` from `countKernel s λ`.
