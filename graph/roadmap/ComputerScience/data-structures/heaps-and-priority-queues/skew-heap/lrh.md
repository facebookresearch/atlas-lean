# Lrh

The number of right-heavy nodes on the left spine, defined by
`lrh .leaf = 0` and `lrh (.node l a r) = rh l r + lrh l`, where
right-heavy means `size l < size r`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`.)
