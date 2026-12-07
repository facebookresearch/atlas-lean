# Observation Factors

The observation factors of epoch `i` at derived-allele frequency `x`. With `a` and `b` the
`counts` (derived, ancestral and total lineages) at boundaries `i` and `i + 1`, and the duration
`t (i + 1) - t i`, the first entry (separate classes) is the product of `lineageTransition` for the
derived count at class size `N i * x` and for the ancestral count at class size `N i * (1 - x)`; the
second entry (merged population) is `lineageTransition` for the total count at size `N i`.
