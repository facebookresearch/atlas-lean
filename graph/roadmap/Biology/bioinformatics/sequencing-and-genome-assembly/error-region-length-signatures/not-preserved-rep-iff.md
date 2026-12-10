# Windows spoiled by a substitution

For `t = u ++ c :: v` and `r = u ++ c' :: v` with
`c ≠ c'`, the window of `r` at `q` is not preserved exactly when its span `q, …, q + k - 1` covers
position `|u|`: `q ≤ |u| < q + k`.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a), Lemma 1, part 1.
