# Edge multisets realizable as an s-t walk

This page asks when a multiset of edges of a directed graph with cycles can be arranged into one walk from the source to the sink. The walk must use each edge exactly as often as the multiset says. This question underlies exact ILP models for minimum flow decomposition into walks.

**Setting.** $G=(V,E)$ is a directed graph (cycles allowed) with unique source $s$ (a node with no incoming edges) and unique sink $t$ (a node with no outgoing edges). A **walk** is a sequence of edges of $E$ in which consecutive edges share an end and a start. An **$s$-$t$ walk** is a walk whose first node is $s$ and whose last node is $t$. For a multiset $W$ of edges, $W(u,v)$ is the number of times $(u,v)$ appears in $W$. Write $\Delta_W(v) = \sum_{(u,v)\in E} W(u,v) - \sum_{(v,u)\in E} W(v,u)$ (in-multiplicity minus out-multiplicity), and call condition (B) the balance condition $\Delta_W(v) = 0$ for $v\notin\{s,t\}$, $\Delta_W(t)=1$, $\Delta_W(s)=-1$. A node $v$ is **reachable from $s$ using only edges of $W$** if there is an $s$-$v$ path whose edges all have $W(u,v)\ge 1$.

**Lemma.** The edges of a multiset $W$ can be ordered into an $s$-$t$ walk traversing each $(u,v)$ exactly $W(u,v)$ times if and only if (B) holds and every node incident to an edge of $W$ is reachable from $s$ using only edges of $W$.

## Expansion

Necessity of (B) is the usual degree count along a walk. For sufficiency, add a return edge $(t,s)$. Then (B) makes the multigraph Eulerian-balanced, and reachability from $s$ makes its support connected, so an Euler circuit exists. Deleting the return edge gives the $s$-$t$ walk.

## Sources

- F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Section 3, Lemma 2, <https://doi.org/10.48550/arXiv.2209.00042>.
