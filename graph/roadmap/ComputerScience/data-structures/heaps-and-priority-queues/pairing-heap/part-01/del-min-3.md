# Del Min

Deletion of the root for a linearly ordered `α`, defined by
`delMin .nil = .nil` and `delMin (.node x hs r) = pass2 (pass1 hs)`.
The node label `x` and the right subtree `r` are both discarded.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `del_min`.)
