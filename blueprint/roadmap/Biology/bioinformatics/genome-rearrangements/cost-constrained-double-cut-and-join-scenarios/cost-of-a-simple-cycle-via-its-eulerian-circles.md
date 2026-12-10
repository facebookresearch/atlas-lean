# Cost of a simple cycle via its Eulerian circles

A simple alternating cycle can pass twice through a vertex. This page asks how the least cost of a shortest 2-break scenario for such a cycle compares with the same cost for the circles obtained by tracing the cycle once and separating its repeated vertices.

**Setting.** A *graph* here is an Eulerian 2-edge-coloured undirected multigraph $G = (V, E^b \cup E^g)$ with black and gray edges, in which every vertex meets as many black edges as gray edges. A **2-break** replaces two black edges $(x_1,x_2),(x_3,x_4)$ by $(x_1,x_3),(x_2,x_4)$ or $(x_1,x_4),(x_2,x_3)$. A *scenario* is a sequence of 2-breaks after which the multisets of black and gray edges are equal, and it is *parsimonious* when it has the minimum number of 2-breaks. A *cost function* $\varphi$ gives a non-negative cost to every 2-break on the vertex set, the cost of a scenario is the sum of the costs of its 2-breaks, and $\mathrm{MCPS}_\varphi(H)$ is the minimum cost under $\varphi$ of a parsimonious scenario for a graph $H$.

A *simple cycle* is a graph $S$ that cannot be decomposed into two or more edge-disjoint alternating (Eulerian) cycles. Every vertex of $S$ meets either one or two black edges, and as many gray edges. A *circle* is a graph where each vertex meets exactly one black and one gray edge.

Fix a vertex $v_0$ of $S$. For every Eulerian cycle $(v_0,\dots,v_{m-1},v_0)$ of $S$, that is, a closed walk that alternates black and gray edges and uses every edge of $S$ exactly once, take the circle $(u_0,\dots,u_{m-1},u_0)$ on $m$ distinct new vertices, in which the edge $(u_i,u_{i+1})$ (indices modulo $m$) has the colour of $(v_i,v_{i+1})$. These are the *Eulerian circles* of $S$; merging back the vertices $u_i$ that come from the same vertex of $S$ recovers $S$. Each Eulerian circle carries the induced cost function $\varphi'$ defined, for $i,j,k,l\in\{0,\dots,m-1\}$, by
$$\varphi'\big((u_i,u_j),(u_k,u_l)\to(u_i,u_k),(u_j,u_l)\big)=\varphi\big((v_i,v_j),(v_k,v_l)\to(v_i,v_k),(v_j,v_l)\big).$$

**Theorem.** For a simple cycle $S$ and a non-negative cost function $\varphi$, the cost of a simple cycle is the minimum cost over its Eulerian circles: $\mathrm{MCPS}_\varphi(S)$ is the least of the numbers $\mathrm{MCPS}_{\varphi'}(O)$, taken over all Eulerian circles $O$ of $S$, each with its induced cost function $\varphi'$.

## Sources

- Pijus Simonaitis, Annie Chateau and Krister M. Swenson, "A general framework for genome rearrangement with biological constraints", *Algorithms for Molecular Biology* 14:15 (2019) (<https://doi.org/10.1186/s13015-019-0149-4>; preprint "A framework for cost-constrained genome rearrangement under Double Cut and Join", arXiv:1802.07515, Section 2.2, theorem on the cost of a simple cycle, proved in the Appendix).
