# Sample-ancestral marginal forest

Let a valid finite tree sequence have genomic coordinate range $[0,L)$ with $L>0$, and let $S$ be a subset of its nodes. Fix $x\in[0,L)$. For each $s\in S$, start at $s$ in the marginal parent graph at $x$ and repeatedly follow the current vertex's unique parent, stopping when there is none. The sample-ancestral marginal forest has as vertices exactly the vertices visited on these paths, including their starting vertices, and as edges exactly the parent–child edges traversed on them. Thus an isolated sample contributes a singleton, and an empty sample set gives the empty forest.

## Depends on

- [Tree sequence tables](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/tables.md)
- [Valid tree sequence tables](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/is-valid.md)
- [Parent graph of tree sequence tables at a position](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/graph-at.md)
- [Valid node and edge tables define a forest at every genomic position](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/valid-node-and-edge-tables.md)

## Proof depends on

None.

## Sources

- J. Kelleher, K. R. Thornton, J. Ashander and P. L. Ralph, Efficient pedigree recording for fast population genetics simulation, PLoS Comput. Biol. 14 (2018), e1006581, doi:10.1371/journal.pcbi.1006581, Fig. 4 and section “Tree sequence simplification,” property 3, p. 12.
