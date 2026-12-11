# Bit vector `B_r`

For an order `k` and a finite string `S` over a linearly ordered
alphabet, the bits `B_r[0], …, B_r[|S| - 1]` of `rightMaxBit` over the zero-based rows of the
suffix array of `S`: a one marks each boundary row of the suffix-array interval of a right-maximal
`k`-mer.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Computation of right-maximal k-mers and node identifiers" (the bit vector `B_r`).
