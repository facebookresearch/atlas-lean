# Mset Heap

The multiset of labels of a heap, defined by
`msetHeap .empty = 0` and
`msetHeap (.hp x hs) = {x} + (hs.map msetHeap).sum`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `mset_heap`.)
