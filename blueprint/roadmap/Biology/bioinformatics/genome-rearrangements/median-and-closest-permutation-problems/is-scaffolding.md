# Scaffolding of contigs into linear chromosomes

For `n` linear contigs, contig `i : Fin n`
having the extremities `(i, false)` and `(i, true)`, a finite set `S` of adjacencies, unordered
pairs `s(x, y)` of extremities, is a scaffolding into `p` linear chromosomes if every adjacency of
`S` joins extremities of two different contigs, no extremity lies in two adjacencies of `S`, `S`
has `n - p` elements (truncated subtraction), and the genome graph, the simple graph on the
extremities whose edges are the `n` contigs, each joining its two extremities, and the adjacencies
of `S`, is acyclic and has exactly `p` connected components. The components are the chromosomes,
and acyclicity says that none of them is circular.

## Sources

- Y. Anselmetti, V. Berry, C. Chauve, A. Chateau, E. Tannier and S. Bérard, "Ancestral gene synteny reconstruction improves extant species scaffolding", BMC Genomics 16 (Suppl 10) (2015) S11, Methods.
