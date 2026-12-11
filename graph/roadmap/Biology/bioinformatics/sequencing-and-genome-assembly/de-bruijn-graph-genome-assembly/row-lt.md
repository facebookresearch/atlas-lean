# Right-to-left row order of a BOSS matrix

A row is a pair `(β, a)` of a label `β` and a
last character `a`. `RowLT r s` holds when the reversal of the label of `r` is lexicographically
smaller than the reversal of the label of `s`, or the two labels are equal and the last character
of `r` is smaller than that of `s`.

## Sources

- C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn graphs*, arXiv:1411.2718 (2014), Section 3.
