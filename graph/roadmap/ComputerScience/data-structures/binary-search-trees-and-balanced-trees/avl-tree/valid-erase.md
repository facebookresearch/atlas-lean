# AVL deletion preserves validity

Let $\alpha$ be a linearly ordered type and let $t$ be a valid AVL tree over $\alpha$: it is ordered
(the binary tree obtained by erasing the cached heights is a binary search tree for $<$: at every
node each key of the left subtree is less than the node's key and the node's key is less than each
key of the right subtree), has correct cached heights (every node stores one more than the larger
cached height of its two subtrees, the empty tree having height $0$), and is balanced (at every node
the cached heights of the two subtrees differ by at most one). Then for every $x \in \alpha$, the
AVL deletion of $x$ from $t$, which rebalances every node on the search path and replaces a deleted
node with two children by the leftmost key of its right subtree, is again a valid AVL tree.
