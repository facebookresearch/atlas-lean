# Letter of an aligned read at a position

For an aligned read `r` and a position `p`,
`r.letterAt p` is `r.seq[p - r.start]?` when `r.start ≤ p` and `none` otherwise.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (positions in the genome to which a read is aligned).
