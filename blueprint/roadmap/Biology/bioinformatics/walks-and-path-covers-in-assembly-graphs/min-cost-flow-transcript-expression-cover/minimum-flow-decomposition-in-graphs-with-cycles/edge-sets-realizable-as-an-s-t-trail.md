# Edge sets realizable as an s-t trail

This page asks when a set of edges of a directed graph with cycles can be arranged into one trail from the source to the sink. A trail uses each edge of the set exactly once. This question underlies exact ILP models for minimum flow decomposition into trails.

**Setting.** $G=(V,E)$ is a directed graph (cycles allowed) with unique source $s$ (a node with no incoming edges) and unique sink $t$ (a node with no outgoing edges). A **walk** is a sequence of edges of $E$ in which consecutive edges share an end and a start. A **trail** is a walk with no repeated edge, and an **$s$-$t$ trail** is a trail whose first node is $s$ and whose last node is $t$. For a set $W$ of edges, $W(u,v)=1$ if $(u,v)\in W$ and $W(u,v)=0$ otherwise. Write $\Delta_W(v) = \sum_{(u,v)\in E} W(u,v) - \sum_{(v,u)\in E} W(v,u)$ (in-multiplicity minus out-multiplicity), and call condition (B) the balance condition $\Delta_W(v) = 0$ for $v\notin\{s,t\}$, $\Delta_W(t)=1$, $\Delta_W(s)=-1$. The **subgraph induced by $W$** has the edges of $W$ and their end nodes. A **strongly connected component** of it is an inclusion-maximal node set $C$ such that for any $x,y\in C$ there are an $x$-$y$ path and a $y$-$x$ path in that subgraph. An edge of $W$ **leaves $C$** if its tail is in $C$ and it is not an edge of $C$.

**Lemma.** For a set $W$ of edges (multiplicities in $\{0,1\}$), the edges can be ordered into an $s$-$t$ trail if and only if (B) holds and every strongly connected component $C \ne \{t\}$ of the subgraph induced by $W$ has an edge of $W$ leaving $C$.

## Expansion

Necessity of (B) is the usual degree count along a trail. For sufficiency, add a return edge $(t,s)$ and use an Euler circuit, as for walks, with multiplicity one. The outgoing-edge condition on strongly connected components is the trail analogue of reachability from $s$, because each component except $\{t\}$ must be exited.

## Sources

- F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Section 3, Lemma 1, <https://doi.org/10.48550/arXiv.2209.00042>.
