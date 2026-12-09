# Minimum source-to-sink path cover size

For a digraph `G` and vertices `s`, `t`,
`G.minSTPathCoverSize s t` is the least cardinality of a finite set `P` of lists with
`G.IsSTPathCover s t P`. It is the infimum `sInf` of a set of natural numbers, so it is `0`
when no such cover exists.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (minimal covers of the read graph).
