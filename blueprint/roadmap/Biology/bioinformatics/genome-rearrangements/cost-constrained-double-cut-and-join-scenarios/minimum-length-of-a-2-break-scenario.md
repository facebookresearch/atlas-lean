# Minimum length of a 2-break scenario

How many 2-breaks are needed to turn the black edges of an Eulerian 2-edge-coloured multigraph into its gray edges, and which cycle decomposition does a shortest such sequence of 2-breaks trace? This page answers both questions for the general graph model behind Double Cut and Join distances.

**Setting.** A *graph* here is an Eulerian 2-edge-coloured undirected multigraph $G = (V, E^b \cup E^g)$ with black and gray edges, $e(G) = |E^b| = |E^g|$. Eulerian means that every vertex meets as many black edges as gray edges. Breakpoint graphs of two genomes (including genomes with unequal gene content, under the usual Double Cut and Join variants) are instances. A **2-break** replaces two black edges $(x_1,x_2),(x_3,x_4)$ by $(x_1,x_3),(x_2,x_4)$ or $(x_1,x_4),(x_2,x_3)$. A *scenario* is a sequence of 2-breaks after which the multisets of black and gray edges are equal (so a parallel black edge must be matched to a distinct gray edge with the same ends, with multiplicity). Its *length* is its number of 2-breaks, and a scenario is *parsimonious* when it has the minimum length. An *alternating cycle* is an Eulerian subgraph of $G$. Let $c(G)$ be the maximum number of cycles in a decomposition of $G$ into edge-disjoint alternating cycles; such a decomposition is a maximum alternating cycle decomposition (MACD).

The *cycles traced* by a scenario $\rho$ are defined as follows. Two black edges are related when one 2-break of $\rho$ replaces both of them (the two new black edges keep the labels of the two edges they replace). Each class of the transitive closure of this relation, together with the gray edges that its black edges are matched to at the end of $\rho$, gives an Eulerian subgraph of $G$. These subgraphs are edge-disjoint and form the cycle decomposition $C(\rho)$ of $G$.

**Theorem.** The minimum length of a 2-break scenario is $l(G) = e(G) - c(G)$, and the cycles traced by any parsimonious scenario form a maximum alternating cycle decomposition.

## Expansion

Each 2-break changes the number of cycles in a best decomposition by at most one, which gives the lower bound $e - c$; splitting one cycle at a time attains it, and conversely a parsimonious scenario must split along a maximum decomposition.

## Sources

- Pijus Simonaitis, Annie Chateau and Krister M. Swenson, "A general framework for genome rearrangement with biological constraints", *Algorithms for Molecular Biology* 14:15 (2019) (<https://doi.org/10.1186/s13015-019-0149-4>; preprint "A framework for cost-constrained genome rearrangement under Double Cut and Join", arXiv:1802.07515, Section 2.2, theorem on the minimum length of a 2-break scenario and the corollary that follows it).
