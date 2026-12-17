# Heap node

Bridge to the existing heap predicate in multiset form: a node is
   `CartesianTree.HeapOrdered` iff its root is `≤` every element of
   both child multisets and both children are heap-ordered.
