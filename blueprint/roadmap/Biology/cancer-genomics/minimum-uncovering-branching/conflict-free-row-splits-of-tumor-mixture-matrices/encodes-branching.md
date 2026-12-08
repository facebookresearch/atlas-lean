# Branching encoding

A digraph `B` on the column supports of `M` is stored from cell
`base` by the number `k` of distinct column supports (cell `base`), one representative column
`cols i` for each support (cells `base + 1 + i`), listing every support once, and `k` parent
pointers (cells `base + 1 + k + i`): pointer `0` means that support `i` has no outgoing arc, and
pointer `j + 1` means that `B` has the arc from support `i` to support `j` and no other arc from
support `i`.
