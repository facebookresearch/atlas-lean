# Polygons and triangulations

A cyclic sequence `v` of `n` points in the real plane forms a simple polygon boundary if
`n ≥ 3`, the vertices are pairwise distinct, and the closed edges satisfy the following conditions:
consecutive edges intersect in exactly their shared endpoint, and distinct nonconsecutive edges
are disjoint. The edge at index `i` joins `v i` to `v (finRotate n i)`, so the last edge closes at
vertex zero and is consecutive to the first edge. No orientation or strict convexity is required.
