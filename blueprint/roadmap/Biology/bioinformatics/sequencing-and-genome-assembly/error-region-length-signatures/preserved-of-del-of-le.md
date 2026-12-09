# Long deletion runs spoil nothing

A deletion `Del_m` with `k ≤ m + 1` leaves every window
of the read preserved: no span of `k` positions covers the run of `m` letters and a position on
each side of it.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a), Lemma 1, part 3 (the range `0 ≤ m ≤ k`).
