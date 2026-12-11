# First-column residue counts

For two alignment columns `x y : Fin N → Option A` and a
residue `a`, the number of sequences `k` with `x k = some a` and no gap at `y k`. Sequences with a
gap in the second column are excluded.

## Sources

- L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633, <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model", the counts `n^i_α` of equation (2), with the pairs that contain a gap discarded.
