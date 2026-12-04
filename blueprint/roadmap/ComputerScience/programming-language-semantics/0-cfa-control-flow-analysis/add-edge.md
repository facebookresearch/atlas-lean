# Adding an edge

`s.addEdge x y` adds `y` to the successors of `x` and adds every token of
`x.sol` to `y`, unless `x = y` or `y` is already a successor of `x`, in which case the state is
unchanged.
