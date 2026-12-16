# Mset del Min

For a heap `h` and a label `x` over a linearly ordered `α`,
if `getMin h = some x`, then
`msetHeap (delMin h) = msetHeap h - {x}`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `mset_del_min`.)
