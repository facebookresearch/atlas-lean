# Del Min

Deletion of the root for a linearly ordered `α`, defined by
`delMin .empty = .empty` and `delMin (.hp x hs) = pass2 (pass1 hs)`.
The node label `x` is discarded. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `del_min`.)
