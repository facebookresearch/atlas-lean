# Bfs Aux

Breadth-first exploration of adjacency lists `adj` from a marked set `seen` and a
queue given by `front` and reversed `rear`, returning the marked set and accumulated
charge within the supplied step budget. Dequeuing a vertex marks and enqueues entries
of its adjacency list whose vertices were previously unmarked, charging one plus the
adjacency length plus twice the number of those entries. Reversing a nonempty rear into
an empty front uses one step and charges the rear length plus one. Exploration stops
with no further charge when the budget is zero or both queue lists are empty.
Membership and state bit-mask operations are charged unit cost.
