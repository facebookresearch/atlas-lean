# Redundancy measure R_new of a signed network

This page defines a topological measure of redundancy for a signed directed network, such as a cellular signaling, transcriptional, metabolic or social network. The measure uses the size of a smallest edge set that keeps every signed pathway. The page also records which values the measure can take.

**Signed network model.** A cellular signaling, transcriptional or metabolic network is a directed graph $G = (V,E,w)$ with edge signs $w:E\to\{-1,+1\}$ (activation or inhibition). The parity of a path $P$ is $\prod_{e\in P} w(e)$. For $E'\subseteq E$, let $\mathrm{reachable}(E')$ be the set of ordered triples $(u,v,x)$ such that the subgraph $(V,E')$ contains a path from $u$ to $v$ of parity $x\in\{-1,1\}$ (the empty path gives $(u,u,1)$). An unsigned network, such as a social network, is the case $w\equiv 1$.

**Binary transitive reduction (BTR).** Given $G$ and a set $E_{\mathrm{critical}}\subseteq E$ of edges that must be kept, find $E'$ with $E_{\mathrm{critical}}\subseteq E'\subseteq E$ and $\mathrm{reachable}(E') = \mathrm{reachable}(E)$ minimizing $|E'|$. An edge is removable when an alternative pathway of the same sign connects its endpoints.

**Definition.** For $E \neq \emptyset$, with $E_{\mathrm{critical}} = \emptyset$ and $E'$ an optimal BTR solution, the redundancy measure is $\mathcal{R}_{\mathrm{new}} = 1 - \frac{|E'|}{|E|}\in[0,1]$, larger values meaning more redundant networks. If $G$ has no self-loops then $\mathcal{R}_{\mathrm{new}} < 1$, because each edge $(u,v)$ with $u \neq v$ forces a nonempty path from $u$ to $v$ in $E'$. With self-loops (autoregulation) the value $1$ occurs: for $E = \{(u,u)\}$ with sign $+1$ the empty path already gives $(u,u,1)$, so $E' = \emptyset$ and $\mathcal{R}_{\mathrm{new}} = 1$. The value $0$ also occurs: the complete bipartite digraph $K_{n/2,n/2}$ on $n$ vertices (two parts of $n/2$ vertices each, an edge from each vertex of the first part to each vertex of the second part, and no other edges, so all edges are directed one way) has $\mathcal{R}_{\mathrm{new}} = 0$.

The source states that the normalization "ensures that $0<\mathcal{R}_{\mathrm{new}}<1$"; this page writes $[0,1]$ because both endpoints are attained, and it excludes $E = \emptyset$, where the ratio is undefined.

## Sources

- Réka Albert, Bhaskar DasGupta, Rashmi Hegde, Gowri Sangeetha Sivanathan, Anthony Gitter, Gamze Gürsoy, Pradyut Paul and Eduardo Sontag, "Computationally efficient measure of topological redundancy of biological and social networks", *Physical Review E* 84 (2011), 036117, <https://doi.org/10.1103/physreve.84.036117>. Preprint version: arXiv:1108.6113 (2011), Section 4 (definition of the redundancy measure), <https://doi.org/10.48550/arXiv.1108.6113>.
