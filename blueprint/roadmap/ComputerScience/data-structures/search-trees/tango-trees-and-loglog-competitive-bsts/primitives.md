# Balanced red-black split and concatenate

`split` and `concatenate` are balanced
red-black operations specified by their inorder traversals: `split_correct` says that splitting
a valid tree at `pivot` yields two valid trees, the first holding the keys below `pivot` (plus
`pivot` itself when `inclusive`) and the second holding the rest; `concatenate_correct` says
that concatenating valid `left` and `right` trees with every key of `left` below every key of
`right` yields a valid tree whose inorder traversal is that of `RedBlackTree.join left right`.
