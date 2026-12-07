# Cut sets of a splicing graph are maximal incompatible sets

Let `S` be a splicing graph
on a finite vertex type, let `σ` be a topological order of its junction graph and let `i` be a
natural number with `1 ≤ i < |V|`. Then `σ` puts the source at position `0` and the sink at
position `|V| - 1`; the arcs crossing the gap `i` (the arcs `(u, v)` with `σ u < i ≤ σ v`) are
pairwise incompatible; every other arc is compatible with one of them; and they form a maximal
set of pairwise incompatible arcs.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 2 (the edges crossing two consecutive nodes of a canonical splicing graph form a maximal set of pairwise incompatible edges).
