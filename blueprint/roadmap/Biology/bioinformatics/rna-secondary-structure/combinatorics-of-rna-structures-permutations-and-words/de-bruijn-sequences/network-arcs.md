# Network Arcs

The arcs of the assignment network of `v`, as pairs of vertex numbers, one entry per arc: an
arc from the source to each word of length `n - 1`; for each block `b < k ^ (n - 1)` and each
`e < k`, an arc from the head word of the edge of `v` at position `b * k + e` to the block `b`; and
an arc from each block to the sink. Parallel arcs, which occur when two edges of a block have the
same head word, are kept as separate entries.
