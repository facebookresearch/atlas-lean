# Iterative compression for odd cycle transversal

For an odd cycle transversal instance
`i`, suppose that for each `P` consisting of the first `j` vertices for some `j`, and each set `X`
of exactly the budget plus one vertices of `P` whose removal leaves a bipartite graph,
`compress P X` gives a transversal of size at most the budget in `P` or correctly reports that
none exists. Then iterative compression with the class of bipartite graphs returns a set if and
only if `i` is feasible. This does not implement or bound the running time of the oracle.
