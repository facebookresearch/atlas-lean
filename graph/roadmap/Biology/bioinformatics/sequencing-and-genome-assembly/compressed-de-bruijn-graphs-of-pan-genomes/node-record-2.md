# Implicit record of a node string

For an order `k`, a finite string `S` over a linearly
ordered alphabet and a node string `ω`, the record `(|ω|, lb, size, suffix_lb)` in which
`[lb, lb + size)` is the zero-based suffix-array interval of `ω` (the rows whose suffix starts with
`ω`, located by binary search, `saSearch`) and `suffix_lb` is the first row of the interval of the
length-`k` suffix of `ω`. For a stop node the source takes instead the row of the sentinel or
separator that ends its string (`NodeRecord`).

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Compressed de Bruijn graph" (the components `len`, `lb`, `size`, `suffix_lb`).
