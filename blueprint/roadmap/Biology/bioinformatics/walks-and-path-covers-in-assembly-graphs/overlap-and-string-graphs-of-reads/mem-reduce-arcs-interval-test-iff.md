# Algorithm 5 outputs the string graph

Let `R` be substring-free, `0 < M`, `Lr` a list
containing every suffix of every reversed read, and `E` a duplicate-free list of the arcs of the
overlap graph entering the read `z`, ordered by nondecreasing length of the left extension (the
lists `Arc(p, z)` for `p = 1, 2, …`). Then the reduction with the interval test keeps exactly the
arcs of the string graph entering `z`, each once, and makes `⌈d_z / M⌉` passes, where `d_z` is the
indegree of `z` in the string graph.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Theorem 31.
