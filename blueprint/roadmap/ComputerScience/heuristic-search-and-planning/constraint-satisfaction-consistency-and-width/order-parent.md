# Parent of a variable in an ordering

For an ordering `d` of the variables of a binary CSP
`P`, the parent of `x` is the neighbor `y` of `x` in the simple constraint graph of `P` with the
least position `d y` among those with `d y < d x`, and there is none if `x` has no such
neighbor.
