# Weighted Genome

The weighted graph that a weighted adjacency list `l` describes on the extremities
`Fin (2n)` of the input `x`: the graph of the listed adjacencies
(`Cslib.Complexity.Karp.edgeGraph`), and on each pair of extremities the sum of the sizes listed
for it, in either orientation. A pair listed once gets its listed size, and a pair not listed
gets `0`.
