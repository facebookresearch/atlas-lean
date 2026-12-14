# Heap merge

Merging the children of a `braun` node yields a heap: if
   `braun (Node l a r)`, `CartesianTree.HeapOrdered l` and
   `CartesianTree.HeapOrdered r`, then
   `CartesianTree.HeapOrdered (heapMerge l r)`. The `braun` parent
   hypothesis is essential (see the module summary).
