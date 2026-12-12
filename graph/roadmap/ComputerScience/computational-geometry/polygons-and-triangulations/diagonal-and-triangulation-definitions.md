# Diagonal And Triangulation Definitions

Diagonal and triangulation predicates for a vertex list `v` and a region `P`, specified by two
criteria. A pair `(i, j)` of vertex indices is a diagonal exactly when `i < j`, `v i ≠ v j`, and
the open segment from `v i` to `v j` lies in the interior of `P`. A set `D` of index pairs and a
set `T` of nondegenerate triangles form a triangulation exactly when all of the following hold:
`D` is an inclusion-maximal set of diagonals in which any two distinct members meet, if at all,
only in points that are endpoints of both; `T` is finite; every vertex of a triangle in `T` is
one of the points `v i`; the closed triangles in `T` have union `P`; distinct triangles in `T`
have disjoint interiors; and the union of the boundaries of the triangles in `T` equals the union
of the polygon edges `[vᵢ, vᵢ₊₁]` (indices mod `n`) and the closed segments `[vᵢ, vⱼ]` for the
pairs `(i, j)` in `D`.
