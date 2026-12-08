# Maximal non-branching path of the de Bruijn graph of complete genomes

For a finite set
`S` of strings and `k : ℕ`, a list `p` of words is a maximal non-branching path of the de Bruijn
graph `G(S, k)` when it is a path with at least one edge (at least two vertices, consecutive
vertices joined by edges of `G(S, k)`, and no vertex repeated, except that the first and the last
may coincide), it is non-branching (no vertex but the first and the last is a junction,
`IsJunction`), and no word `w` makes `w :: p` or `p ++ [w]` such a non-branching path.

## Sources

- I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032, arXiv:1602.05856, Section 2 (paths, non-branching paths and maximal ones; a path there may be a single vertex, and at least one edge is required here).
