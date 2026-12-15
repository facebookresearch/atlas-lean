# Heap Merge

A merge operation on trees over a linearly ordered type, with two
proof fields: for all trees `t1` and `t2`,
`toMultiset (merge t1 t2) = toMultiset t1 + toMultiset t2`, and
whenever `heap t1` and `heap t2`, `heap (merge t1 t2)`. The
multiset field has no heap hypotheses, so this structure strengthens
the corresponding `Heap_Merge` locale contract, whose multiset
clause assumes both inputs are heaps.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1.)
