# Reachability is the closure of the pointer relation from a root

An address `a` is
reachable in a heap graph `H` if and only if some root address `r` of `H` reaches `a` by finitely
many `PointsTo` steps, including none.
