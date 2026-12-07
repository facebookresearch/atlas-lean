# Pruning tree of the proximity model

The pruning tree (`FelsensteinPruning.Tree`) of a
tree with branch lengths under the mutation process at position `i`: a branch of length `t`
carries the matrix `T_i(· | ·; e^{-γ t})`, from the state at the parent to the state at the
child.

## Sources

- Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and Methods, "General phylogenies" (Eq. 28).
