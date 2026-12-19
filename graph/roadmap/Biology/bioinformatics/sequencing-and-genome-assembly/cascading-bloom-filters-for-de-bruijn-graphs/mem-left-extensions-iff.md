# Left extensions are the in-neighbour candidates

For a nonempty word `u`, a word `v` is a
left extension of `u` if and only if `v` has the length of `u` and the de Bruijn edge
`kmerEdge v` of `v` ends where that of `u` starts: `v.tail = u.dropLast`.
