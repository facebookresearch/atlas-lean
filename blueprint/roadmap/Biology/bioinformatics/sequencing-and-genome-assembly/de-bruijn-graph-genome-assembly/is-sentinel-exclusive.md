# Rows ending with `$` are alone in their node

`IsSentinelExclusive M` holds when every row
of `M` that shares its label with a row whose last character is the sentinel `$` also has last
character `$`.

## Sources

- C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn graphs*, arXiv:1411.2718 (2014), Section 3.
