# Merge2

An alternative skew merge over a linearly ordered type.
`merge2 .leaf .leaf = .leaf`;
`merge2 .leaf (.node l2 a2 r2) = .node (merge2 r2 .leaf) a2 l2`;
`merge2 (.node l1 a1 r1) .leaf = .node (merge2 r1 .leaf) a1 l1`.
For two nodes it uses the same `a1 ≤ a2` branch and child swap as
`merge`, recursively with `merge2`. Unlike `merge`, a leaf beside a
node does not stop the recursion immediately.
(T. Nipkow, "Skew Heap", AFP 2014, `Skew_Heap.thy`, `merge2`.)
