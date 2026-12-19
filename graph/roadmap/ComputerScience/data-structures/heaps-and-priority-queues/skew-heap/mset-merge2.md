# Mset merge2

For all trees `t1` and `t2` over a linearly ordered type,
`toMultiset (merge2 t1 t2) = toMultiset t1 + toMultiset t2`, with no
heap hypothesis. Derived here for the `merge2` of T. Nipkow,
"Skew Heap", AFP 2014, `Skew_Heap.thy`.
