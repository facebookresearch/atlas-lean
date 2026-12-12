# Merge Heaps

`mergeHeaps` for extraction (Algorithm A): merge two heaps by comparing
   roots. The result is a heap whenever both arguments are heaps
   (`mergeHeaps_heap`), and the numNodes, height and multiset bounds
   (`mergeHeaps_size`, `mergeHeaps_height`, `mset_mergeHeaps_sort`) need
   no shape hypothesis on the arguments. That is the distinction from
   `ReplaceMin.heapMerge`, whose multiset theorem (`mset_merge`) is
   stated for the children of a `braun` node: `heapMerge` also keeps
   both children's elements (their multisets sum), and it is the
   enclosing deletion, `delMin2`, that drops the parent root.
