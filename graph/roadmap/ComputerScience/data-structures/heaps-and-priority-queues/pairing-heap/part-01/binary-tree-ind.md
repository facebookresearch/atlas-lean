# Binary Tree ind

Strong induction on binary trees by `numNodes`: for a
predicate `P : BinaryTree α → Prop`, if
`∀ t, (∀ s, numNodes s < numNodes t → P s) → P t`, then `P u` for
every binary tree `u`.
