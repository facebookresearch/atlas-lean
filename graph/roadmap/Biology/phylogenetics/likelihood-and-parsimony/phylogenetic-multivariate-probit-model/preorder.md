# Preorder

From the message `outside` at the root, an unlabelled node with branch lengths (t, s) passes
`descend outside m_r s t` to its left child and `descend outside m_l t s` to its right child (m_l,
m_r its children's post-order messages); it lists each tip with the message reaching it and counts
2(6 + 4P) operations and one visit per unlabelled node, one visit per tip.
