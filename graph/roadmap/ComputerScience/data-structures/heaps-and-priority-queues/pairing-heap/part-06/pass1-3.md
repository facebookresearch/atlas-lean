# Pass1

The first right-spine pass for a linearly ordered `α`,
defined by
`pass1 (.node x hsx (.node y hsy hs)) =
link (.node x hsx (.node y hsy (pass1 hs)))`. The remaining cases,
`.nil` and `.node x l .nil`, are returned unchanged.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pass1`.)
