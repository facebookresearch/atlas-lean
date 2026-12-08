# The ambiguous cases

If a non-tail error region `x = [b, e]` of `r` is caused by errors
of two different types `E₁ ≠ E₂`, then either `l(x) = k` and the two types are a substitution and
an insertion `Ins_1`, or `l(x) = k - 1` (written `l(x) + 1 = k`), `r_{e+1} = r_e`, and the two
types are an insertion `Ins_2` and a deletion `Del_0`.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a), Algorithm 1, step 1.
