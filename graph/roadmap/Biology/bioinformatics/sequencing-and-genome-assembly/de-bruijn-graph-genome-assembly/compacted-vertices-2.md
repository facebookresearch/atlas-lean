# Vertices of the compacted de Bruijn graph of complete genomes

For a finite set `S` of
strings and `k : ℕ`, the vertices of the de Bruijn graph `G(S, k)` (`vertices`) that are not an
inner vertex (neither the first nor the last) of a maximal non-branching path
(`IsMaximalNonBranchingPath`): compaction replaces each maximal non-branching path by a single
edge from its first to its last vertex, which removes its inner vertices.

## Sources

- I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032, arXiv:1602.05856, Section 2 (compaction replaces the edges of each maximal non-branching path by one edge; removing the inner vertices that it leaves without edges, and the bound of at least one edge on the paths, are added here).
