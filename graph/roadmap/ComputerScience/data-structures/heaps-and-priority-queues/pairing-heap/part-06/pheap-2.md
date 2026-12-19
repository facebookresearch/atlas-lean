# Pheap

Heap order for a linearly ordered `α`: `pheap .nil` is
`True`, and `pheap (.node x l r)` is
`(∀ y ∈ setTree l, x ≤ y) ∧ pheap l ∧ pheap r`. It imposes no
inequality between `x` and the elements of `r`.
(H. Brinkop and T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_Tree.thy`, `pheap`.)
