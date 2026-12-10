# FM-index rows of a node string

For an order `k`, a text `t` over a linearly ordered
alphabet with the sentinel `⊥` appended (`S = t$`), a pattern `P` and a zero-based row `r ≤ |t|`,
the row `r` lies in the interval `[lb, lb + size)` of the record of `P` exactly when it lies in
the interval `[sp, ep)` that backward search computes for `P` on the Burrows–Wheeler transform of
`t`: the suffix-array interval of a node string is read off the FM-index.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Preliminaries" (backward search returns the `cω`-interval) and section "Operations on the compressed de Bruijn graph".
