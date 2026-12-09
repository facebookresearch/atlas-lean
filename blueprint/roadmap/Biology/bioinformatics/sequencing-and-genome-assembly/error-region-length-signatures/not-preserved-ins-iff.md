# Windows spoiled by an insertion

For an insertion `Ins_p` (`1 ≤ p`) with
`t = u ++ w^{p-1} ++ v` and `r = u ++ w^p ++ v`, where `u` does not end and `v` does not begin with
`w`, the window of `r` at `q` is not preserved exactly when its span `q, …, q + k - 1` covers the
whole run of `p` copies of `w`, the positions `|u|, …, |u| + p - 1`: `q ≤ |u|` and
`|u| + p ≤ q + k`.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a), Lemma 1, part 2.
