# Constraint graph

A `d`-regular constraint multigraph on `V` with alphabet `S`: a rotation
map `graph` with ports `Fin d`, and for each port `e` a relation `constraint e a b` between the
labels `a` of `e.1` and `b` of `(graph.rot e).1`, with
`constraint e a b ↔ constraint (graph.rot e) b a`.
