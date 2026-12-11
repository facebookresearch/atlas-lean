# Choice functions for the query `maxlen`

A function `mx` is a `maxlen` choice function for
`M` when, for every word `u` and every `c`, each value `some β` of `mx u c` satisfies
`IsMaxlen M u c β`, and `mx u c = none` only when no word `β` satisfies `IsMaxlen M u c β`.

## Sources

- C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn graphs*, arXiv:1411.2718 (2014), Section 4.
