# Rose Size

The number of nodes in a rose tree, defined by
`roseSize (.T f ts) = 1 + (ts.map roseSize).sum`.
