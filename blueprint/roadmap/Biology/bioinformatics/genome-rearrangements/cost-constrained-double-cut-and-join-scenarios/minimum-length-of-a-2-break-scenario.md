# Minimum length of a 2-break scenario

This page asks how many 2-breaks are needed to turn the black edges of an Eulerian 2-edge-coloured multigraph into its gray edges. It also asks how a shortest such sequence relates to decompositions of the graph into alternating cycles. Breakpoint graphs of two genomes under Double Cut and Join are instances.

**Setting.** A *graph* here is an Eulerian 2-edge-coloured undirected multigraph $G = (V, E^b \cup E^g)$ with black and gray edges, $e(G) = |E^b| = |E^g|$. Eulerian means that every vertex meets as many black edges as gray edges. Breakpoint graphs of two genomes (including genomes with unequal gene content, under the usual Double Cut and Join variants) are instances. A **2-break** replaces two black edges $(x_1,x_2),(x_3,x_4)$ by $(x_1,x_3),(x_2,x_4)$ or $(x_1,x_4),(x_2,x_3)$. A *scenario* is a sequence of 2-breaks after which the multisets of black and gray edges are equal (so a parallel black edge must be matched to a distinct gray edge with the same ends, with multiplicity). The *length* of a scenario is its number of 2-breaks. $l(G)$ is the minimum length of a scenario for $G$, and a scenario of length $l(G)$ is *parsimonious*. An *alternating cycle* is a cycle in which every vertex meets as many black edges as gray edges. Let $c(G)$ be the maximum number of cycles in a decomposition of $G$ into edge-disjoint alternating cycles (MACD).

The *cycles traced* by a scenario $\rho$ form its cycle decomposition $C(\rho)$. Two black edges are related when some 2-break of $\rho$ replaces both of them, and the two new black edges keep the labels of the two replaced edges. Take the classes of the transitive closure of this relation. At the end of $\rho$, each black edge is matched to a distinct gray edge with the same ends. Each class, together with the gray edges matched to its black edges, is one part of $C(\rho)$, and these parts partition the edges of $G$.

**Theorem.** The minimum length of a 2-break scenario is $l(G) = e(G) - c(G)$, and the cycles traced by any parsimonious scenario form a maximum alternating cycle decomposition.

## Expansion

Each 2-break changes the number of cycles in a best decomposition by at most one, which gives the lower bound $e - c$; splitting one cycle at a time attains it, and conversely a parsimonious scenario must split along a maximum decomposition.

## Sources

- Pijus Simonaitis, Annie Chateau and Krister M. Swenson, "A general framework for genome rearrangement with biological constraints", *Algorithms for Molecular Biology* 14:15 (2019), Theorem 1 and its corollary (<https://doi.org/10.1186/s13015-019-0149-4>; preprint "A framework for cost-constrained genome rearrangement under Double Cut and Join", arXiv:1802.07515, Section 2.2, theorem on the minimum length of a 2-break scenario and its corollary).
