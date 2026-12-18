# Naive Merge

Naive heap merge over a linearly ordered type. A `leaf` on either
side returns the other tree. For nodes, if `a1 ≤ a2` then
`naiveMerge (.node l1 a1 r1) (.node l2 a2 r2) =
.node l1 a1 (naiveMerge r1 (.node l2 a2 r2))`; otherwise it is
`.node l2 a2 (naiveMerge (.node l1 a1 r1) r2)`. In particular, the
recursive result stays in the right subtree rather than being swapped
to the left as in skew `merge`.
(T. Nipkow (ed.), *Functional Data Structures and Algorithms*, 2025,
§14.1.)
