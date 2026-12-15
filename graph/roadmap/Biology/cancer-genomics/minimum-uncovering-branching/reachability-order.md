# Reachability Order

The reachability order of a directed graph `arc` with no nonempty directed cycle:
`x ≤ y ↔ Relation.ReflTransGen arc x y`, that is, `y` is reachable from `x` by a possibly empty
directed path. On distinct vertices, comparison therefore means reachability by a nonempty
path.
