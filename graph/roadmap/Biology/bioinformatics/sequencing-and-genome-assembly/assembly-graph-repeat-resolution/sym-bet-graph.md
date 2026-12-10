# Symmetric best-hit graph

For `genome : V → ι` and a score `s : V → V → α` valued in a
linear order, `symBetGraph genome s` is the simple graph on the genes `V` in which `u` and `v`
are adjacent when `IsBestMatch genome s u v` and `IsBestMatch genome s v u`.

## Sources

- D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010), Section 2.1 (the SymBets graph `G`).
