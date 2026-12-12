# Rank query `rank_1`

For a bit vector `B` and a zero-based position `i`, the number of
ones among `B[0], …, B[i]`, the position `i` included: the bit-vector form of `BWT.rank`, which
counts a letter before a row.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Preliminaries" (`rank_1(B, i)`, the number of ones in `B` up to and including position `i`).
