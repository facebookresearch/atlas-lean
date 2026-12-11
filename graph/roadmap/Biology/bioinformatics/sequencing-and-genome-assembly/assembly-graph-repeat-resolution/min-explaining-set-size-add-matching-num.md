# Minimal covers by maximum matching

Let `R` be a finite set of aligned reads that is valid
for the haplotype length `n`, and suppose that every vertex of `readGraph R n` lies on a path from
`source` to `sink`. Then the size of a smallest explaining set of completely consistent
haplotypes plus the matching number of the bipartite double cover
`doubleCover (readReachability R n)` (two copies of the irredundant reads, `r` in the first joined
to `s` in the second when the read graph has a path from `r` to `s`) equals the number of
irredundant reads.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (a minimal cover can be computed by solving a maximum matching problem), and Methods, section "Proof of Dilworth's Theorem".
