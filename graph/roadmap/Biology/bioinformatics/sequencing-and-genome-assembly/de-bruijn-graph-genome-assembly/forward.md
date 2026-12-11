# The navigation primitive `forward`

In the graph of order `k = u.length` of the matrix `M`,
`forward M u a` is `some w`, where `w = (u ++ [a]).rtake k` is the last `k` characters of `u`
followed by `a`, when `u` has an outgoing edge labelled `a` (`HasEdge`) and `w` labels a node
(`IsNode`); otherwise it is `none` (the source's `NULL`).

## Sources

- C. Boucher, A. Bowe, T. Gagie, S. J. Puglisi and K. Sadakane, *Variable-order de Bruijn graphs*, arXiv:1411.2718 (2014), Sections 3 and 4.
