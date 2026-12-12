# Pass2

The right fold with `merge` for a linearly ordered `α`,
defined by `pass2 [] = .empty` and
`pass2 (h :: hs) = merge h (pass2 hs)`. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `pass2`.)
