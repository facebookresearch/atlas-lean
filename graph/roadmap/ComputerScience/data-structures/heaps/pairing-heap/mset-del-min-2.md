# Mset del Min

For a tree `h` and a label `x` over a linearly ordered `α`,
if `isRoot h` and `getMin h = some x`, then
`msetTree (delMin h) = msetTree h - {x}`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `mset_del_min`.)
