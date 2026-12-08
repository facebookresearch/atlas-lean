# Powered constraint

With `r = (t + 1) / 2`, labels `a` at `u` and `b` at `v` satisfy the
powered constraint when some assignment `f : V → S` agrees with both,
`f (walkEnd G r u w) = a w` and `f (walkEnd G r v w) = b w` for every port walk `w`, and satisfies
`G.constraint e (f e.1) (f (G.graph.rot e).1)` for every port `e` with
`inNeighborhood G r u e.1` and `inNeighborhood G r v (G.graph.rot e).1`, that is, every constraint
of `G` between the two neighborhoods.
