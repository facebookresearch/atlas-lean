# Rows of the interval of a record

For an order `k`, a finite string `S` over a linearly
ordered alphabet, a word `ω` and a zero-based row `r < |S|`, the row `r` lies in the interval
`[lb, lb + size)` of the record of `ω` exactly when the suffix of row `r` starts with `ω`: the
interval is the suffix-array interval of `ω`.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Compressed de Bruijn graph" (`[lb..lb + size - 1]` is the `ω`-interval).
