# Arcs into the sink

For a finite set `R` of aligned reads, a haplotype length `n` and an
irredundant read `r`, the read graph has the arc `read r → sink` exactly when `r.1.stop = n`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction", Definition (Read graph) (edges from all reads ending at position `n` to the sink).
