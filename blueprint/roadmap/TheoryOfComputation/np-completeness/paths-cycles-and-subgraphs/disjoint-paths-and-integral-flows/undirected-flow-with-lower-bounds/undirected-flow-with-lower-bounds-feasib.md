# Undirected Flow With Lower Bounds Feasible

There is an integral flow `f` from `s` to `t` that is feasible for the symmetric edge
capacities (it vanishes off the orientations of the edges, is at most `c({u, v})` on both
orientations of `{u, v}`, and is conserved at every vertex other than `s` and `t`), uses only
one direction of each edge, meets each lower bound in the used direction, and has net flow into
`t` at least `R`.
