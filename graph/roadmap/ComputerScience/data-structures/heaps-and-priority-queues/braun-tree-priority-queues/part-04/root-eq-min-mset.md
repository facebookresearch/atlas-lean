# Root? eq Min mset

On a non-empty heap, `SplayTree.root?` is the minimum of the multiset of
   elements: if `CartesianTree.HeapOrdered t` and `t ≠ Leaf` then
   `SplayTree.root? t = Min_mset (msetTree t)`.
