# Braun size merge

The heapMerge of a `braun` node's children is `braun`, with numNodes the sum of the sizes:
   if `braun (Node l a r)` then `braun (heapMerge l r)` and
   `numNodes (heapMerge l r) = numNodes l + numNodes r`.
