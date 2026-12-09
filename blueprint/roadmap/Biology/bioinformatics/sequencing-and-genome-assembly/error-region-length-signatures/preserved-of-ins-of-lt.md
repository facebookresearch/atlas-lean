# Long insertion runs spoil nothing

An insertion `Ins_p` with `p > k` leaves every window
of the read preserved: no span of `k` positions covers the whole run of `p` letters.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a), Lemma 1, part 2 (the range `1 ≤ p ≤ k`).
