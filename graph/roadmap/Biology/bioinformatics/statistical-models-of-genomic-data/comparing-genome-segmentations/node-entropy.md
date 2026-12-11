# Structural entropy of a bin set relative to a parent set

`nodeEntropy X U P = -(g(U) / 2m) * log₂ (V(U) / V(P))`. With `U` the bins of a node and `P`
those of its parent this is Eq. (1); with `U = {i}` and `P` the bins of the leaf holding bin `i`
it is Eq. (2). Lean's conventions `x / 0 = 0` and `Real.logb 2 0 = 0` apply.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Eqs. (1) and (2).
