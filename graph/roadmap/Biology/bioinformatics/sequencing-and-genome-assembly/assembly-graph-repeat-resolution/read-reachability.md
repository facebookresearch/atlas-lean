# Path relation between irredundant reads

For a finite set `R` of aligned reads and a
haplotype length `n`, `readReachability R n` is the digraph on `IrredundantRead R` with an arc
`a → b` exactly when `readGraph R n` has a walk of positive length from `read a` to `read b`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Methods, section "Proof of Dilworth's Theorem" (an edge between `r` and `s` if there is a path from `r` to `s` in the read graph).
