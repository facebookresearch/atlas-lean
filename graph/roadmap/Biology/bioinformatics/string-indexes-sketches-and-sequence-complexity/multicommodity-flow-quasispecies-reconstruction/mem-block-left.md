# Reads of the first amplicon in a block

For `j = i`, the vertex `read j r _` lies in
`block A m i w` exactly when `overlapLength A i ≤ r.length` and the suffix of `r` of length
`overlapLength A i` is `w`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Lemma 1 (the side `C ∩ V_i` of a clique).
