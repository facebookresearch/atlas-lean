# Link

Linking the first two right-spine nodes for a linearly
ordered `α`, defined by
`link (.node x hsx (.node y hsy hs)) = if x < y then
.node x (.node y hsy hsx) hs else .node y (.node x hsx hsy) hs`.
The remaining cases, `.nil` and `.node x l .nil`, are returned
unchanged. (H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `link`.)
