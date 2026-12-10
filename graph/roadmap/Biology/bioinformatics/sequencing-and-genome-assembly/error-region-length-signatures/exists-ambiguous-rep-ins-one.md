# A substitution and an insertion `Ins_1` give the same region

For letters `x ≠ y` and every
`k ≥ 1` there are a read `r`, true sequences `t₁` and `t₂` and a solidity predicate for which one
non-tail error region `[b, e]` of `r`, of length `k`, is caused both by a substitution from `t₁`
and by an insertion `Ins_1` from `t₂`. The proof takes `r = x^k y x^k`, `t₁ = x^{2k+1}`,
`t₂ = x^{2k}`, the region `[1, k]` and the words that do not contain `y` as the solid ones.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a), Algorithm 1, step 1.
