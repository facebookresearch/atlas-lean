# Tree-sequence simplification

Given a tree sequence and a chosen subset of its nodes as samples, simplification (Kelleher, Thornton, Ashander and Ralph 2018, section "Tree sequence simplification") produces the smallest tree sequence that still describes the history of those samples, characterized by four properties: every marginal tree equals the subtree of the corresponding input tree induced by the samples; every non-sample vertex of a marginal tree has at least two children, so unary non-sample vertices are suppressed, while a sample vertex is kept even when it is unary (in the boundary case of two samples, one the only child of the other, the output tree is that two-vertex chain); nodes and edges ancestral to none of the samples are removed; and no two adjacent edges $(\ell, x, p, c)$ and $(x, r, p, c)$ remain that could be merged into $(\ell, r, p, c)$. The algorithm works backward in time from the samples, propagating the segments of ancestral material each node carries and recording an edge whenever segments of different samples meet, in the manner of Hudson's coalescent simulation algorithm with events fixed by the recorded history; its running time is linear in the number of input edges in the reported benchmarks. Simplification does not keep every event of an ancestral recombination graph: Wong et al. (2024, section on sample-resolved graphs and Fig. 3) show that it removes a grand most recent common ancestor reached after every segment has coalesced and an edge created by a recombination that falls in non-ancestral material.

## Expansion

1. Establish the joint characterization of the simplified node and edge tables: agreement with the reduced sample marginal forest at each position, no unary non-sample vertices there, removal of nodes and edges ancestral to no sample, and no redundant adjacent edge rows. Specify how retained input nodes are identified across positions and prove uniqueness up to a single consistent renumbering.
2. Specify the edge-processing and mutation-remapping rules of the backward sweep using the ancestral-segment map. Prove that the sweep produces the reduced sample marginal forest at every genomic position and preserves every selected sample's genotype.
3. Account for both omissions in Wong et al. (2024), Fig. 3: the grand most recent common ancestor reached after every segment has coalesced, and the edge created by recombination in non-ancestral material.

## Depends on

- [Tree sequence tables](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/tables.md)
- [Parent graph of tree sequence tables at a position](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/graph-at.md)
- [Sample-ancestral marginal forest](sample-ancestral-marginal-forest.md)
- [Reduced sample marginal forest](reduced-sample-marginal-forest.md)
- [Redundant adjacent edge rows](adjacent-redundant-edge-rows.md)
- [Ancestral-segment map in the simplification sweep](simplification-ancestral-segment-map.md)

## Proof depends on

- [Valid node and edge tables define a forest at every genomic position](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/valid-node-and-edge-tables.md)

## Sources

- J. Kelleher, K. R. Thornton, J. Ashander and P. L. Ralph, Efficient pedigree recording for fast population genetics simulation, PLoS Comput. Biol. 14 (2018), e1006581, section "Tree sequence simplification" and Fig. 7. <https://doi.org/10.1371/journal.pcbi.1006581>
- Y. Wong et al., A general and efficient representation of ancestral recombination graphs, Genetics 228 (2024), iyae100, Fig. 3 and the surrounding text. <https://doi.org/10.1093/genetics/iyae100>
