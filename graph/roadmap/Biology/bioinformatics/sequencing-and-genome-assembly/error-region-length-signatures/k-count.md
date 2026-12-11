# `k`-count

The `k`-count of a word `s` in a multiset of reads is the total number of its
occurrences as a `k`-mer of the reads, each read counted with its multiplicity: the sum over the
reads `r'` of the number of positions `i` with `i + k ≤ |r'|` and `S_k(i) = s` in `r'`. The
`k`-count `KC_k(p)` of position `p` of a read `r` is `kCount k reads (lmer k r p)`.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (1) "Calculating k-mers and k-counts".
