# Minimum chain covers of the read poset

Let `R` be a finite set of aligned reads that is
valid for the haplotype length `n`, and suppose that every vertex of `readGraph R n` lies on a
path from `source` to `sink`. Call a finite set `C` of finite sets of irredundant reads a chain
cover when any two distinct reads in one member of `C` are joined by a path of the read graph in
one direction and every irredundant read lies in some member of `C`. Then the least number of
members of a chain cover is the size of a smallest explaining set of completely consistent
haplotypes.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (statement headed "Dilworth's Theorem" and Algorithm 2), and Methods, section "Proof of Dilworth's Theorem".
