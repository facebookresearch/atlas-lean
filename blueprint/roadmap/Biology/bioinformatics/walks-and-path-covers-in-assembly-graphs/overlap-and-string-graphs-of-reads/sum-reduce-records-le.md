# I/O bound of the reduction

Let `R` be substring-free, `0 < M` and `Lr` a list containing
every suffix of every reversed read. If, for every read `z` of `reads`, `E z` is a duplicate-free
list of the arcs of the overlap graph entering `z` ordered by nondecreasing left-extension length,
and every read of `reads` has indegree at most `d` in the string graph, then reducing all of them
reads or writes at most `3 (∑_z |E z|) ⌈d / M⌉` records: the bound `3 |E(G_O)| ⌈d / M⌉` of the
source, with `|E(G_O)|` counted as `∑_z |E z|`.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Theorem 31.
