# Has Path Edge Partition hypercube Graph iff

An odd-dimensional hypercube with `q < 2 ^ 32` admits a path edge partition of
length `m` exactly when `m ≤ q` and `m ∣ q * 2 ^ (q - 1)`. The cutoff belongs to
the copied construction and ensures that the exponent of 2 in a positive admissible
`m` is less than 32. Necessity holds for all odd `q` by
`HasPathEdgePartition.hypercubeGraph_necessary`. Erde proved the full criterion for
all odd `q` in *Decomposing the cube into paths* (arXiv:1310.6776,
Discrete Math. 336 (2014), 41–45).
