# Admissible partitions of the nodes of a tree

The nodes of a rooted binary tree `T` are
addressed by their paths from the root (`nodeAddrs T`), lists of steps (`false` to the left child,
`true` to the right child), and each edge of `T` joins a node `p` to a child `p ++ [false]` or
`p ++ [true]`; `addrGraph` joins every address to these two children. For a finite set `V` of
addresses (the nodes) and a set `τ` of addresses (the tips), this is the finite set of partitions
of `V` in which every part contains exactly one element of `τ` and induces a connected subgraph of
`addrGraph`.

## Sources

- M. D. Hall and C. Colijn (2019), section "New Approaches", which defines the admissible partitions of the node set of a phylogeny with one sampled tip per host: each part holds the tip of one host and induces a connected subgraph.
