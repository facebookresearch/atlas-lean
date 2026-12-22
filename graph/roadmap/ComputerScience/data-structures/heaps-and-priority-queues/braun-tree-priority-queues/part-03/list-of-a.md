# List Of A

Extract by repeatedly merging children: `listOfA Leaf = []` and
   `listOfA (Node l a r) = a :: listOfA (mergeHeaps l r)` — emit the root,
   mergeHeaps the children, and repeat. Well-founded on `numNodes t`, since
   `numNodes (mergeHeaps l r) = numNodes l + numNodes r`.
