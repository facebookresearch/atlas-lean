# ILP reachability encoding of s-t walks

This page is about the integer constraints that model one source-to-sink walk or trail in exact ILP formulations of minimum flow decomposition on graphs with cycles. It asks for which edge traversal counts the node labels and tree-edge selectors of this encoding can be chosen.

**Setting.** $G=(V,E)$ is a directed graph (cycles allowed) with unique source $s$ (no incoming edges) and unique sink $t$ (no outgoing edges). For walk $i$, take integer traversal counts $x_{uvi}\ge0$ for each edge $(u,v)\in E$ ($x_{uvi}\in\{0,1\}$ for trails), not all zero. Require at most one unit leaving $s$, $\sum_{(s,v)\in E} x_{svi}\le 1$, and conservation at internal nodes, $\sum_{(u,v)\in E} x_{uvi} = \sum_{(v,w)\in E} x_{vwi}$ for every $v\notin\{s,t\}$. An edge $(u,v)$ is **selected** if $x_{uvi}\ge1$, and a node is **selected** if it is incident to a selected edge.

Add integer labels $d_{vi}\ge0$ for every $v\in V$. The source gets $d_{si}=1$. For every node $v\ne s$, $d_{vi}=0$ if and only if $v$ has no selected in-edge. Add binaries $y_{uvi}$ for every edge, with $y_{uvi}=1$ only on selected edges. For each selected node $v\ne s$, exactly one selected in-edge $(u,v)$ has $y_{uvi}=1$, and that edge satisfies $d_{vi} \ge d_{ui}+1$. These are all the constraints of the encoding.

The **two conditions of the walk lemma** concern the multiset $W$ of edges with $W(u,v)=x_{uvi}$. Write $\Delta_W(v) = \sum_{(u,v)\in E} W(u,v) - \sum_{(v,u)\in E} W(v,u)$ (in-multiplicity minus out-multiplicity). The first condition is the balance condition (B): $\Delta_W(v) = 0$ for $v\notin\{s,t\}$, $\Delta_W(t)=1$ and $\Delta_W(s)=-1$. The second condition is that every node incident to an edge of $W$ is reachable from $s$ by a path using only edges of $W$.

**Lemma.** Fix the traversal counts $x_{uvi}$ as above, so that the labels $d_{vi}$ and the selectors $y_{uvi}$ are the only unknowns. These constraints are feasible if and only if the two conditions of the walk lemma hold.

## Expansion

The labels $d$ strictly increase along the selected in-edges with $y_{uvi}=1$. So these edges form a spanning arborescence rooted at $s$ over all selected nodes, and this is exactly reachability. Conversely, a BFS tree from $s$ supplies feasible $d$ and $y$: take $d_{vi}$ to be the number of nodes of a shortest $s$-$v$ path over selected edges, or $0$ if there is no such path.

## Sources

- F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Section 3, Lemma 3, <https://doi.org/10.48550/arXiv.2209.00042>.
