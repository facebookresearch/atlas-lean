# Node-centric de Bruijn graph `B_k(R)`

The vertices are the `k`-mers of the reads
(`readKmers R k`), each labelled by itself. There is one arc from `u` to `v` exactly when
`CompactedDeBruijn.deBruijnAdj` holds, that is `u.tail = v.dropLast`: for `k`-mers, the last
`k - 1` letters of `u` are the first `k - 1` letters of `v`, `σ(u)[2 : k] = σ(v)[1 : k - 1]`. Every
arc has weight `1`.

## Sources

- C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly", Bioinformatics 39(3) (2023), btad124, Section 2.2.
