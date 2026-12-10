# The caterpillar tree shape with `n` leaves

For `n ≥ 1`, the rooted binary
caterpillar with `n` leaves as a labelled digraph on `Fin (2 * n - 1)`: vertices
`0, …, n - 2` form the internal spine and vertices `n - 1, …, 2 * n - 2` are the
leaves. Edges point from parent to child: `u → v` exactly when `u < n - 1` and one
of these holds: `v = u + 1 < n - 1` (spine edge), `v = n - 1 + u` (leaf child of
spine vertex `u`), or `u = n - 2` and `v = 2 * n - 2` (second leaf child of the last
spine vertex). For `n = 1`, this is the one-vertex tree. `caterpillar 0` is the
empty digraph on `Fin 0`, which is not a rooted tree.
