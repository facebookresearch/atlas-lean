# The applicative simulation condition

When names have decidable equality, `SimCond R M N`
holds when `M` and `N` are closed and, whenever `M` evaluates to an abstraction `λ. M'`, the term
`N` evaluates to an abstraction `λ. N'` such that `M' ^ P` and `N' ^ P` are related by `R` for
every closed term `P`.
