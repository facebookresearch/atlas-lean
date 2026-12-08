# The shape of a planar binary tree as a binary tree

Let $t$ be a planar rooted binary tree.
This is its unlabelled shape as a binary tree of Mathlib (`BinaryTree Unit`, whose leaves are
`nil`): a leaf becomes `nil`, and a node with subtrees $l$ and $r$ a node with the shapes of $l$
and $r$, in this order.
