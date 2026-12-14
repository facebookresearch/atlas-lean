# Rlh

The number of nodes on the right spine that are not right-heavy,
defined by `rlh .leaf = 0` and
`rlh (.node l a r) = (1 - rh l r) + rlh r`, where right-heavy means
`size l < size r` and subtraction is in `ℕ`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`.)
