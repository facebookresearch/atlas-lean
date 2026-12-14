# Each source-to-sink path spells one haplotype

Let `R` be a finite set of aligned reads,
let `n` be a haplotype length, and let `p` be a path of `readGraph R n` from `source` to
`sink`. Then exactly one haplotype `h : Fin n → α` contains every read `r` whose
vertex `read r` lies on `p`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (a path in the read graph from the source to the sink corresponds to a haplotype that is completely consistent with `R`).
