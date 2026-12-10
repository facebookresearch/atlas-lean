# An insertion `Ins_2` and a deletion `Del_0` give the same region

For letters `x ≠ y` and
every `k ≥ 2` there are a read `r`, true sequences `t₁` and `t₂` and a solidity predicate for which
one non-tail error region `[b, e]` of `r`, of length `k - 1` and with `r_{e+1} = r_e`, is caused
both by an insertion `Ins_2` from `t₁` and by a deletion `Del_0` from `t₂`. The proof takes
`r = x^k y y x^k`, `t₁ = x^k y x^k`, `t₂ = x^k y x y x^k`, the region `[2, k]` and the words
without two consecutive letters `y` as the solid ones.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a), Algorithm 1, step 1.
