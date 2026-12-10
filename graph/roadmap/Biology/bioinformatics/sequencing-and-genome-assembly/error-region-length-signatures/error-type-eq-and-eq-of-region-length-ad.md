# Short regions determine the error

If a non-tail error region `x = [b, e]` of `r` is
caused by an error of type `E₁` from `t₁` and also by an error of type `E₂` from `t₂`, and
`l(x) < k - 1` (written `l(x) + 1 < k`), then `E₁ = E₂` and `t₁ = t₂`: the length of the region and
whether `r_{e+1} = r_e` determine the type of the error and its correction.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a), Algorithm 1, step 1.
