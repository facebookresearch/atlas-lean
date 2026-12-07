# WDCJInput

An input of wDCJ-dist, two weighted genomes on the same genes: the genes in unary (`n`
entries `true`), then the weighted adjacency lists of `g₁` and of `g₂` over the extremities
`0, …, 2n - 1` (gene `i` has tail `2i` and head `2i + 1`), each entry `((u, v), w)` an adjacency
`uv` of intergene size `w`. Under the canonical bitstring encoding its natural numbers are
written in binary.
