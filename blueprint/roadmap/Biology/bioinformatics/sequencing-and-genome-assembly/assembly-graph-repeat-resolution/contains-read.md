# Haplotype containing a read

A haplotype `h : Fin n → α` contains an aligned read `r`
when `r.letterAt p = some (h p)` for every `p : Fin n` at which `r.letterAt p` is `some`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (a read obtained as a substring of a haplotype).
