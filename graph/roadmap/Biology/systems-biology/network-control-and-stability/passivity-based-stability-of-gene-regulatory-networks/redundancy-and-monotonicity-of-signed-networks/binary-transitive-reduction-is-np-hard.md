# Binary transitive reduction is NP-hard

This page is about the computational complexity of binary transitive reduction (BTR). BTR deletes as many edges as possible from a signed directed network while it keeps, for every ordered pair of vertices, the parities of the paths between them. The question is how hard it is to solve BTR exactly.

**Signed network model.** A cellular signaling, transcriptional or metabolic network is a directed graph $G = (V,E,w)$ with edge signs $w:E\to\{-1,+1\}$ (activation or inhibition). The parity of a path $P$ is $\prod_{e\in P} w(e)$. For $E'\subseteq E$, let $\mathrm{reachable}(E')$ be the set of ordered triples $(u,v,x)$ such that the subgraph $(V,E')$ contains a path from $u$ to $v$ of parity $x\in\{-1,1\}$ (the empty path gives $(u,u,1)$). An unsigned network, such as a social network, is the case $w\equiv 1$.

**Binary transitive reduction (BTR).** Given $G$ and a set $E_{\mathrm{critical}}\subseteq E$ of edges that must be kept, find $E'$ with $E_{\mathrm{critical}}\subseteq E'\subseteq E$ and $\mathrm{reachable}(E') = \mathrm{reachable}(E)$ minimizing $|E'|$. An edge is removable when an alternative pathway of the same sign connects its endpoints.

**Minimum equivalent digraph problem.** Given a directed graph $(V,E)$, find a smallest $E'\subseteq E$ such that $(V,E')$ contains a path from $u$ to $v$ whenever $(V,E)$ does.

**Theorem.** Consider BTR with $w\equiv 1$ and $E_{\mathrm{critical}} = \emptyset$: this is the minimum equivalent digraph problem, so BTR is NP-hard.

## Sources

- Réka Albert, Bhaskar DasGupta, Rashmi Hegde, Gowri Sangeetha Sivanathan, Anthony Gitter, Gamze Gürsoy, Pradyut Paul and Eduardo Sontag, "Computationally efficient measure of topological redundancy of biological and social networks", *Physical Review E* 84 (2011), 036117, <https://doi.org/10.1103/physreve.84.036117>. Preprint version: arXiv:1108.6113 (2011), Section III (network model), Section IV (BTR problem, NP-hardness), <https://doi.org/10.48550/arXiv.1108.6113>.
