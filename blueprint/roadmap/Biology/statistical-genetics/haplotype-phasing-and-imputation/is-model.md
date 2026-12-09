# Is Model

`G` is a localized haplotype-cluster model for the multiset `H` of haplotypes when: (1) the root
is the only vertex with no incoming edge and the terminal node the only vertex with no outgoing
edge; (2) the root has level `0`, the terminal node level `M`, and each edge goes from a vertex at
level `i` to a vertex at level `i + 1`, where `i` is its marker index; (3) two edges with the same
parent and the same allele (marker and label) are equal; (4) every haplotype in `H` is spelled by a
complete path (its edge at marker index `i` is labeled with the haplotype's allele at `i`), and
every edge lies on a spelling path of some haplotype in `H`. No probability properties are assumed.
