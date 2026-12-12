# Read graph

For a finite set `R` of aligned reads and a haplotype length `n`,
`readGraph R n` is the digraph on `ReadVertex (IrredundantRead R)` whose arcs are
`source → read r` when `r.1.start = 0`, `read r → sink` when `r.1.stop = n`, and
`read a → read b` when `(precedenceGraph R).transReduction` has the arc `a → b`; there are no
other arcs.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction", Definition (Read graph).
