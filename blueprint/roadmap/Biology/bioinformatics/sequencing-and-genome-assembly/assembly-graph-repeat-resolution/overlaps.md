# Overlapping reads

For aligned reads `r`, `r'`, `r.Overlaps r'` is the inequality
`max r.start r'.start < min r.stop r'.stop`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (two reads overlap if there are positions to which they are both aligned).
