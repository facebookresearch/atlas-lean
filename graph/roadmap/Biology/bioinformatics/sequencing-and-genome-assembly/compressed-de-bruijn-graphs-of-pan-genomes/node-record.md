# Implicit node record

The four components `(len, lb, size, suffix_lb)` that the implicit
representation stores for a node of the compressed de Bruijn graph: the length `len` of its
string `ω`, the left boundary `lb` and the size `size` of the suffix-array interval
`[lb..lb + size - 1]` of `ω`, and the left boundary `suffix_lb` of the interval of the length-`k`
suffix of `ω`. The source makes one exception: for a stop node, whose string ends with the sentinel
`$` or a separator `#`, it sets `suffix_lb` to the row of the suffix that starts with that
character, so Fig. 3 lists the stop node `CG$` of `ACTACGTACGTACG$` as `(3, 6, 1, 1)` (one-based
rows). `nodeRecord` uses the interval of the length-`k` suffix for every node.

## Sources

- T. Beller and E. Ohlebusch, *A representation of a compressed de Bruijn graph for pan-genome analysis that enables search*, Algorithms Mol. Biol. 11 (2016), 20, section "Compressed de Bruijn graph" (the node form `(len, lb, size, suffix_lb)`, Fig. 3).
