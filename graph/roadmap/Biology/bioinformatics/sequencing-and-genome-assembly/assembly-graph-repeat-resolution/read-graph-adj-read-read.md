# Arcs between reads

For a finite set `R` of aligned reads, a haplotype length `n` and
irredundant reads `a`, `b`, the read graph has the arc `read a → read b` exactly when the
transitive reduction of `precedenceGraph R` has the arc `a → b`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction", Definition (Read graph).
