# `k`-mer of a suffix-array row

For an order `k`, a finite string `S` over a linearly
ordered alphabet and a zero-based row `r`, the first `k` letters of the suffix of row `r` (all of
it when it is shorter).

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Computation of right-maximal k-mers and node identifiers" (the `k`-mer `S[SA[i]..SA[i] + k - 1]` of row `i`).
