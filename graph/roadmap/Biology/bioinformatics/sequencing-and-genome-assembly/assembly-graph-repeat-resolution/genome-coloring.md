# Genome coloring of the symmetric best-hit graph

For `genome : V → ι` and a score
`s : V → V → α` valued in a linear order, `genomeColoring genome s` is the coloring of
`symBetGraph genome s` by `ι` that gives each gene `v` the color `genome v`.

## Sources

- D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010), Section 2.1 (the SymBets graph is `g`-partite, with one group of vertices per genome).
