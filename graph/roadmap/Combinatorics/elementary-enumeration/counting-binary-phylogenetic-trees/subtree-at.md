# The subtree at an address

Let $t$ be a planar rooted binary tree. A node of $t$ is
addressed by its path from the root, a list of directions (`false` for the left child, `true` for
the right child). This is the subtree of $t$ rooted at the node with address $p$, or nothing when
$t$ has no node with address $p$.
