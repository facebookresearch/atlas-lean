# Precedence digraph on irredundant reads

For a finite set `R` of aligned reads,
`precedenceGraph R` is the digraph on `IrredundantRead R` with an arc `a → b` exactly when
`a.1.Precedes b.1`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction", Definition (Read graph), first and second conditions on edges.
