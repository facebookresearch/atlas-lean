# Explaining reads by consistent haplotypes (read form)

Let `R` be a finite set of
aligned reads that is valid for the haplotype length `n`. The completely consistent haplotypes
form an explaining set for `R` if and only if, for every irredundant read `r`, the vertex
`read r` lies on some path of `readGraph R n` from `source` to `sink`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction", Proposition.
