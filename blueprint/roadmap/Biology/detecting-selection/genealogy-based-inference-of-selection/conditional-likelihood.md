# Conditional Likelihood

Structured-coalescent likelihood of the boundary lineage counts given a trajectory `x`: zero
unless `x` is `Admissible`; otherwise the product, over the epochs `i` before
`mutationEpoch frequency x`, of the separate-class factor of `observationFactors` at frequency
`frequency (x i)`, times the product, over the epochs from it on, of the merged-population factor.
