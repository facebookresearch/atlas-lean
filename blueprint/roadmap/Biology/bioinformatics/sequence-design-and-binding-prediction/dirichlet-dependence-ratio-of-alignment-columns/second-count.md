# Second-column residue counts

For two alignment columns `x y : Fin N → Option A` and a
residue `b`, the number of sequences `k` with no gap at `x k` and `y k = some b`. Sequences with a
gap in the first column are excluded.

## Sources

- L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633, <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model", the counts `n^j_β` of equation (2), with the pairs that contain a gap discarded.
