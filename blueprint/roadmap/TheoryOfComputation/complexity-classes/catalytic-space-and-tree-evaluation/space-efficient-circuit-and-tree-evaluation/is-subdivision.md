# Is Subdivision

A subdivision replaces each edge by a nonempty directed path. Original vertices are
embedded injectively; path interiors are fresh and disjoint. Every vertex and edge of the
subdivision belongs to the original vertices or these replacement paths. This is a subdivision
predicate for loopless digraphs `G`: if `G` has a loop `u → u`, no `H` satisfies it, not even
`G` itself, since the replacement path of that loop starts and ends at the image of `u` and
must have no repeated vertex.
