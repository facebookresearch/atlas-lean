# Read preceding another read

For aligned reads `r₁`, `r₂`, `r₁.Precedes r₂` says that
`r₁.start < r₂.start`, that `r₁` and `r₂` overlap and that `r₁` agrees with `r₂` on their
overlap.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction", Definition (Read graph), first and second conditions on edges.
