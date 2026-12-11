# Size Heap

The number of `hp` nodes in a heap, defined by
`sizeHeap .empty = 0` and
`sizeHeap (.hp x hs) = 1 + (hs.map sizeHeap).sum`.
