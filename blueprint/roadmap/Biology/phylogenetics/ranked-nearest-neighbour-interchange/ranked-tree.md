# Ranked Tree

A ranked phylogenetic tree on `n` leaves, recorded by its cluster representation
`[C_1, …, C_{n-1}]`: `clusters t` is the set of leaves below the internal node of rank
`t.val + 1`. Leaves are labelled bijectively by `Fin n` and internal-node ranks are
`1, …, n - 1` with the heap property via `IsRankedClusters`; equality of cluster
sequences is tree identity.
