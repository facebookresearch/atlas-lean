# Cost of a simple cycle via its Eulerian circles

This page concerns the minimum cost of a shortest 2-break scenario on a simple cycle, which is a graph that cannot be split into two or more alternating cycles. It asks how this cost relates to the same cost on the circles obtained by tracing the simple cycle along its Eulerian walks.

**Setting.** A *graph* here is an Eulerian 2-edge-coloured undirected multigraph $G = (V, E^b \cup E^g)$ with black and gray edges. Eulerian means that every vertex meets as many black edges as gray edges. A **2-break** replaces two black edges $(x_1,x_2),(x_3,x_4)$ by $(x_1,x_3),(x_2,x_4)$ or $(x_1,x_4),(x_2,x_3)$. A *scenario* is a sequence of 2-breaks after which the multisets of black and gray edges are equal. A scenario of minimum length (number of 2-breaks) is *parsimonious*. Let $c(G)$ be the maximum number of cycles in a decomposition of $G$ into edge-disjoint alternating cycles, where in an alternating cycle every vertex meets as many black edges as gray edges. A *simple cycle* is a graph $S$ with $c(S) = 1$. A *circle* is a graph in which each vertex meets exactly one black edge and exactly one gray edge.

A *cost function* $\varphi$ assigns a non-negative cost to every 2-break on $V$, that is, to every 2-break on the complete graph with vertex set $V$. The cost of a scenario is the sum of the costs of its 2-breaks. $\mathrm{MCPS}_\varphi(G)$ is the minimum cost of a parsimonious scenario for $G$ under $\varphi$.

*Eulerian circles.* Take a simple cycle $S$, a vertex $v_0$ of $S$, and a closed walk $(v_0, v_1, \ldots, v_{m-1}, v_0)$ that uses every edge of $S$ exactly once and alternates black and gray edges. Its *Eulerian circle* is the circle $(u_0, \ldots, u_{m-1}, u_0)$ on $m$ distinct new vertices. In this circle, the edge from $u_i$ to $u_{i+1}$ has the colour of the walk's edge from $v_i$ to $v_{i+1}$. The circle carries the cost function $\varphi'$ on 2-breaks on $\{u_0, \ldots, u_{m-1}\}$ given by $\varphi'((u_i,u_j),(u_k,u_l)\to(u_i,u_k),(u_j,u_l)) = \varphi((v_i,v_j),(v_k,v_l)\to(v_i,v_k),(v_j,v_l))$. $S$ is recovered from an Eulerian circle by merging the vertices $u_i$ that stand for the same vertex of $S$.

**Theorem.** For any non-negative cost function $\varphi$ on 2-breaks, the cost of a simple cycle is the minimum cost over its Eulerian circles: $\mathrm{MCPS}_\varphi(S) = \min_{O}\ \mathrm{MCPS}_{\varphi'}(O)$, the minimum taken over the Eulerian circles $O$ of $S$.

## Sources

- Pijus Simonaitis, Annie Chateau and Krister M. Swenson, "A general framework for genome rearrangement with biological constraints", *Algorithms for Molecular Biology* 14:15 (2019) (<https://doi.org/10.1186/s13015-019-0149-4>; preprint "A framework for cost-constrained genome rearrangement under Double Cut and Join", arXiv:1802.07515, Section 2.3, theorem on the cost of a simple cycle, proved in the Appendix).
