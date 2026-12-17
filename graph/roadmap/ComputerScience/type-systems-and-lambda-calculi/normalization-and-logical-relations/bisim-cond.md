# The applicative bisimulation condition

When names have decidable equality,
`BisimCond R M N` holds when `simOp R M N` and `simOp (flip R) N M` hold: the pair is matched by
`R` from `M` to `N`, and by the converse of `R` from `N` to `M`.
