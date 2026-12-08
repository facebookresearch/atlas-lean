# Source-to-sink path cover

For a digraph `G` and vertices `s`, `t`,
`G.IsSTPathCover s t P` says that every list in the finite set `P` is a path of `G` from `s` to
`t` (`G.IsPathBetween s t`) and that every vertex of `G` is an entry of some list in `P`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (a set of paths from the source to the sink covering all vertices is a cover of the read graph).
