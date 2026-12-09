# Linear probing with tombstones and periodic rebuilding

For a positive capacity `n`,
keys with decidable equality, a hash function, and a positive insertion period `R`, supply a
model whose transition function uses `query`, `insert`, and `erase`, with a rebuilding function
satisfying `Rebuilt` on every valid table. Queries stop at a matching key or a free slot and skip
other keys and tombstones. Deletion writes a tombstone; insertion writes the first free or
tombstone slot. `periodicStep` rebuilds immediately after each `R` successful insertions,
reinserting all live keys into a free table in an unspecified order.

The finite-table conventions are a scan of at most `n` slots, fresh-key insertions, deletion
of present keys, and an insertion counter initially zero after a rebuild. Failed operations
return no next state. Validity requires unique, probe-reachable keys; no finiteness assumption
on the key universe is needed. `ClassicalPeriod n R x` expresses `R = n / (2x)` exactly, with
no rounding convention. `Hovers hash hn R step x states calls` permits either alternating
phase, with exactly `(1 - 1/x)n` keys at the even states. These exact equalities restrict the
parameters to integral populations and periods. The model's period and hovering predicates are
required to coincide with these definitions; existence of a hovering workload is not asserted.
No expected-time bound is asserted.

## Sources

- Michael A. Bender, Bradley C. Kuszmaul, and William Kuszmaul, *Linear Probing Revisited: Tombstones Mark the Demise of Primary Clustering*, FOCS 2021, arXiv:2107.01250; Donald E. Knuth, *The Art of Computer Programming*, Volume 3: *Sorting and Searching*, second edition, Addison-Wesley, 1998.
