# Feasible instances of ORIENTED k-COLORING

The instance's arc list has an oriented `k`-coloring (Klostermeyer and MacGillivray 2004;
Sopena 2016): there are an oriented graph `T` on `Fin k`, with no loops and no pair of
opposite arcs, and a map `c` to `Fin k` sending every arc `(u, v)` of the list to an arc
`(c u, c v)` of `T`. As this library's encoding, `c` is defined on all of `ℕ`, not only on
the vertices `< n`.
