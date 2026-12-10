# Bit `B_r(r)` at the boundary rows

For an order `k`, a finite string `S` over a linearly
ordered alphabet and a zero-based row `r < |S|`, the bit `B_r[r]` is set exactly when some
right-maximal repeat `u` of length `k` starts the suffix of row `r` and that suffix is the
lexicographically smallest suffix of `S` starting with `u` (no earlier row starts with `u`) or the
lexicographically largest one (no later row starts with `u`).

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Computation of right-maximal k-mers and node identifiers" (definition of `B_r`).
