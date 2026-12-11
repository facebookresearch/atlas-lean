# Law of the observed array

Mapping each of `n` independent pairs to
`xⱼ = Wzⱼ + εⱼ` gives the product over **columns** of `N(0,Σ)`, where `Σ = WWᵀ + diag(ψ)`. This does
not assert independence or dependence between views of one column. For two one-feature views,
`W = I₂` and unit noise variances give `Σ = 2I₂`, so the two observed coordinates are independent
in that case.
