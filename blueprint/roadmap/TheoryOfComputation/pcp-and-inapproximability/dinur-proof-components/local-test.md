# Local Test

Two partial assignments `A` and `B` pass the test at the port `j` of `u`, with
`v = (G.graph.rot (u, j)).1`, when one of `A u`, `A v`, `B u`, `B v` is `none`, or when
`A u = B u = some x`, `A v = B v = some y` and `G.constraint (u, j) x y` holds.
