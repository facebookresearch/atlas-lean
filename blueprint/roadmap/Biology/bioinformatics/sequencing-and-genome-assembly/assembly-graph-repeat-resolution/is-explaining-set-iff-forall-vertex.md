# Explaining reads by consistent haplotypes

Let `R` be a nonempty finite set of aligned
reads that is valid for the haplotype length `n`. The completely consistent haplotypes form an
explaining set for `R` if and only if every vertex of `readGraph R n` lies on some path from
`source` to `sink`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction", Proposition.
