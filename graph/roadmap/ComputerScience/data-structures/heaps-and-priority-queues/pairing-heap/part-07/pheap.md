# Pheap

Heap order for a linearly ordered `α`: `pheap .empty` is
`True`, and `pheap (.hp x hs)` is
`∀ h ∈ hs, (∀ y ∈ msetHeap h, x ≤ y) ∧ pheap h`. It imposes no
condition excluding empty children. (T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `pheap`.)
