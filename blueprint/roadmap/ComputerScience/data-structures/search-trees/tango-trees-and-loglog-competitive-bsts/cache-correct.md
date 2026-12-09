# Correctness of cached reference depths

The empty auxiliary tree is correct. At a node
holding `key` with child subtrees `left` and `right`: both children are correct; every address
holding `key` in `P` has length equal to the cached depth of `key`; the cached `minimum` and
`maximum` of `key` bound the cached depth of every key in the whole subtree; and both bounds
are attained by some key in the subtree.
