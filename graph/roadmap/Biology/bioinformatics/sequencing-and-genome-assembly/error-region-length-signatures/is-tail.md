# Tail region

An interval `[b, e]` of start positions of `k`-mers of `r` is a tail when it
touches an end of the read: `b = 0` or `e + k = |r|` (the source's `b = 1` or `e = n - k + 1`,
with positions from `1`).

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a).
