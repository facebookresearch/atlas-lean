# Minimal explaining sets are minimal covers

Let `R` be a finite set of aligned reads that
is valid for the haplotype length `n`, and suppose that every vertex of `readGraph R n` lies on
a path from `source` to `sink`. Then a smallest explaining set of completely consistent
haplotypes has as many haplotypes as a smallest set of paths from `source` to `sink` covering
all vertices.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (an explaining set of completely consistent haplotypes is precisely a cover of the read graph).
