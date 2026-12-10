# Parsimonious 2-break cost as a sum over a MACD

This page concerns the minimum total cost of a shortest 2-break scenario on an Eulerian 2-edge-coloured multigraph, when each 2-break carries a non-negative cost. It asks how that cost relates to the costs of the cycles in the maximum alternating cycle decompositions of the graph.

**Setting.** A *graph* here is an Eulerian 2-edge-coloured undirected multigraph $G = (V, E^b \cup E^g)$ with black and gray edges, $e(G) = |E^b| = |E^g|$. Eulerian means that every vertex meets as many black edges as gray edges. A **2-break** replaces two black edges $(x_1,x_2),(x_3,x_4)$ by $(x_1,x_3),(x_2,x_4)$ or $(x_1,x_4),(x_2,x_3)$. A *scenario* is a sequence of 2-breaks after which the multisets of black and gray edges are equal (so a parallel black edge must be matched to a distinct gray edge with the same ends, with multiplicity). A scenario of minimum length (number of 2-breaks) is *parsimonious*. An *alternating cycle* is a cycle in which every vertex meets as many black edges as gray edges. A MACD of $G$ is a decomposition of $G$ into edge-disjoint alternating cycles with the maximum number of cycles. Each such cycle is itself a graph.

A *cost function* $\varphi$ assigns a cost to every 2-break on $V$, that is, to every 2-break on the complete graph with vertex set $V$. The cost of a scenario is the sum of the costs of its 2-breaks. $\mathrm{MCPS}_\varphi(G)$ is the minimum cost of a parsimonious scenario for $G$ under $\varphi$.

**Theorem.** For any non-negative cost function $\varphi$ on 2-breaks, the minimum cost of a parsimonious scenario equals $\mathrm{MCPS}_\varphi(G) = \min_{C\ \text{a MACD of}\ G}\ \sum_{c\in C}\mathrm{MCPS}_\varphi(c)$.

## Expansion

Because 2-breaks inside different cycles never interact in a parsimonious scenario, costs add over the cycles.

## Sources

- Pijus Simonaitis, Annie Chateau and Krister M. Swenson, "A general framework for genome rearrangement with biological constraints", *Algorithms for Molecular Biology* 14:15 (2019), Theorem 2 (<https://doi.org/10.1186/s13015-019-0149-4>; preprint "A framework for cost-constrained genome rearrangement under Double Cut and Join", arXiv:1802.07515, Section 2.3, theorem on the sum of costs over a MACD).
