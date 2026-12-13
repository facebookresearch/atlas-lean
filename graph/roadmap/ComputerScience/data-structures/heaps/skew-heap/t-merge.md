# T merge

The recursive-equation count of skew `merge`, as a natural
number. If either input is `leaf`, the count is `1`. For nodes, it is
`(if a1 ≤ a2 then T_merge (.node l2 a2 r2) r1 else
T_merge (.node l1 a1 r1) r2) + 1`. Thus it counts one per recursive
equation or call, including the leaf case, following `merge`'s
branches; it is not wall-clock runtime and does not price reuse of a
persistent state. (T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`; T. Nipkow (ed.), *Functional Data
Structures and Algorithms*, 2025, Appendix B.10.)
