# Redundant read

For a finite set `R` of aligned reads and an aligned read `r`,
`r.IsRedundantIn R` says that some read `r' ∈ R` with `r' ≠ r` covers every position of `r`
(`r'.start ≤ r.start` and `r.stop ≤ r'.stop`) and `r` agrees with `r'` on their overlap.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction", Definition (Read graph) (a read is redundant if another read overlaps it completely and the two reads agree on their overlap).
