# Right extensions are the out-neighbour candidates

For a nonempty word `u`, a word `v` is
a right extension of `u` if and only if `v` has the length of `u` and the de Bruijn edge
`kmerEdge u` of `u` ends where that of `v` starts: `u.tail = v.dropLast`.
