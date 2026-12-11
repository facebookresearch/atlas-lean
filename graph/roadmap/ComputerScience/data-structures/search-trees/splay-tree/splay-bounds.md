# Splay bounds

In an ordered tree, every key in the left subtree
of `splay x t` is `< x` and every key in the right subtree is `> x`.
It is used for `inorder_nipkowInsert_of_not_mem`, which splices an absent
key into the inorder traversal at its sorted position.
