# Merge Pairs

Pair merging for a linearly ordered `α`, defined by
`mergePairs [] = .empty`, `mergePairs [h] = h`, and
`mergePairs (h1 :: h2 :: hs) = merge (merge h1 h2) (mergePairs hs)`.
(T. Nipkow, "Pairing Heap", AFP 2016,
`Pairing_Heap_List1.thy`, `merge_pairs`.)
