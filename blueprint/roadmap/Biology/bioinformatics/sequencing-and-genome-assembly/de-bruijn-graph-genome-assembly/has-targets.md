# Rows labelled `a` keep their targets

`HasTargets M a` holds when, for every row `(β, a)`
of `M` with last character `a`, the word `(β ++ [a]).drop 1` is the label of a row of `M`.

## Sources

- C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn graphs*, arXiv:1411.2718 (2014), Section 3.
