# Inside a right-maximal `k`-mer interval

For an order `k ≥ 1`, a finite string `S` over a
linearly ordered alphabet and a word `x` with `|x| ≥ k` that occurs in `S`, the suffix-array
interval of `x` is a subinterval of the interval of some right-maximal repeat `u` of length `k`
(every row whose suffix starts with `x` starts with `u`) exactly when the length-`k` prefix of `x`
is a right-maximal repeat of `S`.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Construction of the space-efficient representation" (the length-`k` prefix of `cω` is a right-maximal repeat if and only if the `cω`-interval is a subinterval of a right-maximal `k`-mer interval).
