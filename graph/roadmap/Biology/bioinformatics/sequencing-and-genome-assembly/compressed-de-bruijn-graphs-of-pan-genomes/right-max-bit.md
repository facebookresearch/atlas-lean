# Bit `B_r(r)`

For an order `k`, a finite string `S` over a linearly ordered alphabet and a
zero-based row `r`, the bit is set when the suffix of row `r` has at least `k` letters, its
length-`k` prefix `u` is a right-maximal repeat of `S`, and `r` is the first or the last row of
the suffix-array interval `[sp, ep)` of `u` (`r = sp` or `r + 1 = ep`, with the interval located
by `saSearch`). By `rightMaxBit_eq_true_iff` the last condition says that the suffix of row `r` is
the lexicographically smallest or the lexicographically largest suffix of `S` that starts with
`u`.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Computation of right-maximal k-mers and node identifiers" (the bit vector `B_r`).
