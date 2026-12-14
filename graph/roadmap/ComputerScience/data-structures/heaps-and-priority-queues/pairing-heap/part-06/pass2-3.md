# Pass2

The second right-spine pass for a linearly ordered `α`,
defined by `pass2 .nil = .nil` and
`pass2 (.node x hsx hs) = link (.node x hsx (pass2 hs))`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pass2`.)
