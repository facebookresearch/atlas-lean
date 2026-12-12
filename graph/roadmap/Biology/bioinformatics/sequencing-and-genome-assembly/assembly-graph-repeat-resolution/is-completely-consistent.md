# Completely consistent haplotype

For a finite set `R` of aligned reads, a haplotype
`h : Fin n → α` is completely consistent with `R` when some path `p` of `readGraph R n` from
`source` to `sink` has `ContainsRead h r.1` for every vertex `read r` of `p`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (a path in the read graph from the source to the sink corresponds to a completely consistent haplotype).
