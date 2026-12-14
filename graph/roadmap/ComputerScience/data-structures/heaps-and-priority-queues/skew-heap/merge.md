# Merge

Skew-heap merge over a linearly ordered type. A `leaf` on either
side returns the other tree. For nodes, if `a1 ≤ a2` then
`merge (.node l1 a1 r1) (.node l2 a2 r2) =
.node (merge (.node l2 a2 r2) r1) a1 l1`; otherwise it is
`.node (merge (.node l1 a1 r1) r2) a2 l2`. Thus equal roots take the
first branch, and the children are swapped at every recursive node.
(T. Nipkow, "Skew Heap", AFP 2014, `Skew_Heap.thy`, `merge`.)
