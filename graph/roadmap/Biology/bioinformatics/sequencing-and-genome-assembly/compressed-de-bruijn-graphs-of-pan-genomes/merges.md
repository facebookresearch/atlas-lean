# Merge step

For an order `k`, a finite string `S` over an alphabet with decidable equality
and nodes `u` and `v`, the step from `u` to `v` is merged by compression when `u` is the only
predecessor of `v` and `v` is the only successor of `u` (there may be several edges `(u, v)`).

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Compressed de Bruijn graph".
