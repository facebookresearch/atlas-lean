# Output and passes of the reduction

Let `0 < M`, let `red` be a transitive relation that
strictly increases a weight `f`, and let `E` be a duplicate-free list of arcs ordered by
nondecreasing weight. Then the reduction keeps exactly the arcs of `E` that no arc of `E` reduces,
in the order of `E`, and makes `⌈k / M⌉` passes, where `k` is their number.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Lemmas 28–30 and proof of Theorem 31.
