# Merging upper hulls

With `(i, j, t) := upperTangent Hl Hr`, return the vertices of `Hl`
up to index `i` followed by the vertices of `Hr` from index `j`, that is
`Hl.take (i + 1) ++ Hr.drop j`, together with `t`, the number of orientation tests of the tangent
search.
