# Cluster Graph

A cluster graph for `M` markers with allele types `A i` on the multigraph `V`: a root vertex, a
terminal vertex, a level in `{0, …, M}` for each vertex, a marker index in `{0, …, M - 1}` for each
edge (markers are zero-based), and for each edge a label, an allele of its marker. No condition
links these data; `IsModel` states the model's conditions.
