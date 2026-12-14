# Windows spoiled by a deletion

For a deletion `Del_m` with `t = u ++ c^{m+1} ++ v` and
`r = u ++ c^m ++ v`, where `u` does not end and `v` does not begin with `c`, the window of `r` at
`q` is not preserved exactly when its span `q, …, q + k - 1` covers the run of `m` copies of `c`
together with the position on each side of it, the positions `|u| - 1, …, |u| + m`: `q < |u|` and
`|u| + m < q + k`.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a), Lemma 1, part 3.
