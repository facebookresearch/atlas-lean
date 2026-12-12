# Lemma: consistency partitions the arcs into bipartite cliques

For every stage `i`, the
blocks `blocks A m i` of the overlap words partition the arcs from the reads of `A i` to the reads
of `A (i + 1)`: each is a bipartite clique with a vertex in both amplicons, distinct blocks are
disjoint, and a read of `A i` has an arc to a read of `A (i + 1)` exactly when a block contains
both.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Lemma 1.
