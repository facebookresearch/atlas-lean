# Join23

The overall 2-3-tree `join` (Ex. 10.3): descend into the taller side,
or build a `Node2` at equal heights. Following the general idea of the
`join` function for red–black trees, `joinL23` / `joinR23` return a
`Upi23`, which `treei` turns into a tree. The stated properties are
`complete23` and `inorder23` only (`complete_join23`, `inorder_join23`;
the book does not ask for `bst` here).
