# Correction of a deletion

If a non-tail error region `[b, e]` is caused by a deletion
`Del_m` with `m ≥ 1`, then `r_{e+1}` is a letter `c` and the true sequence is the read with a
second copy of `c` inserted at position `e + 1`, between `r_e` and `r_{e+1}`.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a), Algorithm 1, step 1.
