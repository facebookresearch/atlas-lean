# List-edge-colouring conjecture for loopless multigraphs

Does every [edge-indexed multigraph](../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md) $M$ with finitely many vertices and finitely many edges have [list chromatic index](multigraph-list-chromatic-index.md) equal to its [chromatic index](multigraph-chromatic-index.md), that is,

$$
\chi'_\ell(M) = \chi'(M)?
$$

The multigraphs here are the finite loopless multigraphs: every edge has two distinct endpoints, and distinct edges may join the same two vertices; parallel edges count as adjacent. The question is about multigraphs, not only simple graphs, and about lists on edges.

Borodin, Kostochka and Woodall state this for multigraphs as part (a) of their Conjecture A, call it the list colouring conjecture, and attribute it to independent formulations by Vizing, by Gupta, by Albertson and Collins, and by Bollobás and Harris; they also record that Galvin settled it for bipartite multigraphs. McDonald states it as the list-edge-colouring conjecture for graphs with multiple edges but no loops. This page does not assert that the conjecture holds.

## Depends on

- [Edge-indexed multigraph](../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md)
- [Chromatic index of a loopless multigraph](multigraph-chromatic-index.md)
- [List chromatic index of a loopless multigraph](multigraph-list-chromatic-index.md)

## Proof depends on

None.

## Expansion

A good expansion develops, on separate pages with their own sources, the easy inequality between the two indices and Galvin's bipartite case, and keeps the general question as this marked node, in the multigraph setting (parallel edges allowed, no loops) rather than its case for simple graphs.

## Sources

- O. V. Borodin, A. V. Kostochka and D. R. Woodall, "List edge and list total colourings of multigraphs", *Journal of Combinatorial Theory, Series B* 71(2):184–204, 1997, doi:10.1006/jctb.1997.1780: Section 1, p. 185 (Conjecture A(a), $\chi'_{\mathrm{list}}(G) = \chi'(G)$ for every multigraph $G$, and its attribution); abstract, p. 184 (Galvin's bipartite case).
- J. McDonald, "On Galvin orientations of line graphs and list-edge-colouring", arXiv:1508.01820v1, 2015: Section 1, pp. 1–2 (the list-edge-colouring conjecture $\chi'_l(G) = \chi'(G)$ for graphs with multiple edges but no loops).
- This topic was found through the Left to Solve catalog, <https://lefttosolve.com/p/wpc-list-edge-colouring-conjecture>.
