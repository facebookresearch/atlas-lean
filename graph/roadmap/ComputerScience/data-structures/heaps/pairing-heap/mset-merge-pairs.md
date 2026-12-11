# Mset merge Pairs

For every list `hs` of heaps over a linearly ordered `α`,
`msetHeap (mergePairs hs) = (hs.map msetHeap).sum`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `mset_merge_pairs`.)
