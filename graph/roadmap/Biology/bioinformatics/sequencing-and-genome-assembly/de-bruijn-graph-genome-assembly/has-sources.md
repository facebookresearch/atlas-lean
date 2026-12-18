# Rows ending with `u` have in-neighbours

`HasSources M u` holds when, for every row of `M`
whose label `β` ends with `u`, some row `(γ, b)` of `M` satisfies `(γ ++ [b]).drop 1 = β`.

## Sources

- C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn graphs*, arXiv:1411.2718 (2014), Section 3.
