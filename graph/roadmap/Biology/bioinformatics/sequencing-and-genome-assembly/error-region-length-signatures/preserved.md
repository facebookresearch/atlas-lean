# Preserved window

The window of a read `r` at `q` is preserved from the true sequence `t`
when it equals the window of `t` at the same offset from the start, `q`, or, when
`|r| ≤ q + |t|`, the window of `t` at the same offset from the end, `q + |t| - |r|`.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a), Lemma 1 (the `k`-mers of `r` that the error leaves correct).
