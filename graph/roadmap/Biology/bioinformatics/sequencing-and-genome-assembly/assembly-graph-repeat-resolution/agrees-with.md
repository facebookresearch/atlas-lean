# Reads agreeing on their overlap

For aligned reads `r`, `r'`, `r.AgreesWith r'` says that
for every position `p < r.stop` at which both `r.letterAt p` and `r'.letterAt p` are `some`,
`r.letterAt p = r'.letterAt p`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (two reads agree on their overlap if they agree at all of these positions).
