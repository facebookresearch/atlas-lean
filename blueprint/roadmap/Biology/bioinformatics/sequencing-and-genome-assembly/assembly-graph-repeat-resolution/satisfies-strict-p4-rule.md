# Strict `P₄` rule

`SatisfiesStrictP4Rule R w` says: for all `u u' : S` and `v v' : P` with `R u v`, `R u v'`,
`R u' v'` and `¬ R u' v`, if `max (w u v) (w u' v') ≤ w u v'`, then
`w u v + w u' v' < w u v'`.

## Sources

- R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap digraphs*, arXiv:1504.04616 (2015), Section 3.1.
