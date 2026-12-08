# Occurrence list of a record

For a finite string `S` over a linearly ordered alphabet and
an implicit node record `R`, the list `[SA[lb], SA[lb + 1], …, SA[lb + size - 1]]` of the text
positions stored in the rows of the interval `[lb, lb + size)` of `R` (zero-based rows).

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Compressed de Bruijn graph" (the list `[SA[i] | lb ≤ i ≤ lb + size - 1]`).
