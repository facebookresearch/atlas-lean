# Del Left heap

Deleting the leftmost element preserves the heap invariant: if
   `CartesianTree.HeapOrdered t` and `delLeft t = some (x, t')` then
   `CartesianTree.HeapOrdered t'`.
