# Edges of the compacted de Bruijn graph of complete genomes

For a finite set `S` of strings
and `k : ℕ`, the maximal non-branching paths `p` of the de Bruijn graph `G(S, k)`
(`IsMaximalNonBranchingPath`): compaction replaces each by a single edge from its first to its last
vertex, so the compacted graph is a multigraph whose edges are these paths.

## Sources

- I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032, arXiv:1602.05856, Section 2 (compaction of the maximal non-branching paths; the bound of at least one edge on the paths is added here).
