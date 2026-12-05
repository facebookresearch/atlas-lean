# The nodes of a tree with an extra tip at its root

For a rooted binary tree `T`, this is
the node set of `T*`, the tree `T` with one extra tip attached to its root by a new edge: the extra
tip has the empty address, and each node of `T`, with address `p` in `T`, has the address
`false :: p`.

## Sources

- M. D. Hall and C. Colijn (2019), section "New Approaches", where `T*` is obtained from `T` by attaching a single extra tip to the root of `T` by a single edge.
