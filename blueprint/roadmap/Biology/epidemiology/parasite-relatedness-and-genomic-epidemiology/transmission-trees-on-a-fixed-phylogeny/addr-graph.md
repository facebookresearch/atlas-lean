# The infinite rooted binary tree on addresses

This is the simple graph on lists of booleans
in which two lists are adjacent exactly when one of them is the other with one boolean appended.
Read as addresses of nodes (paths from the root, `false` for a step to the left child and `true`
for a step to the right child), `p ++ [false]` and `p ++ [true]` are the children of `p`.

## Sources

- original to this formalization, which addresses the nodes of rooted binary trees as `nodeAddrs` does; M. D. Hall and C. Colijn (2019), section "New Approaches", take the subtree at a node `u` to consist of `u`, all its descendants and the edges between them.
