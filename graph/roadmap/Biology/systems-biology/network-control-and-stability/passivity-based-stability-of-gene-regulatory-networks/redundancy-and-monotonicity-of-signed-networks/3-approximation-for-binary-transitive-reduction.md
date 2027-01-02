# 3-approximation for binary transitive reduction

This page is about computing binary transitive reduction (BTR) efficiently. How fast, and how close to the optimum, can an algorithm find a small edge set that keeps all signed pathways of a signed directed network?

**Signed network model.** A cellular signaling, transcriptional or metabolic network is a directed graph $G = (V,E,w)$ with edge signs $w:E\to\{-1,+1\}$ (activation or inhibition). The parity of a path $P$ is $\prod_{e\in P} w(e)$. For $E'\subseteq E$, let $\mathrm{reachable}(E')$ be the set of ordered triples $(u,v,x)$ such that the subgraph $(V,E')$ contains a path from $u$ to $v$ of parity $x\in\{-1,1\}$ (the empty path gives $(u,u,1)$). An unsigned network, such as a social network, is the case $w\equiv 1$.

**Binary transitive reduction (BTR).** Given $G$ and a set $E_{\mathrm{critical}}\subseteq E$ of edges that must be kept, find $E'$ with $E_{\mathrm{critical}}\subseteq E'\subseteq E$ and $\mathrm{reachable}(E') = \mathrm{reachable}(E)$ minimizing $|E'|$. An edge is removable when an alternative pathway of the same sign connects its endpoints. A set $E'$ is feasible when it meets these constraints, and the optimum size is the minimum of $|E'|$ over all feasible $E'$.

**Theorem.** For BTR on a graph $G$ with $n = |V|$ vertices, a polynomial-time algorithm with worst-case time $O(n^3)$ returns a feasible $E'$ at most $3$ times the optimum size (a $3$-approximation).

## Remarks

The source's claims beyond the statement above. In empirical evaluations the algorithm's solutions are within an extra $10\%$ of the optimum, and it handles networks of up to about five to ten thousand nodes (Section IV.B).

## Sources

- Réka Albert, Bhaskar DasGupta, Rashmi Hegde, Gowri Sangeetha Sivanathan, Anthony Gitter, Gamze Gürsoy, Pradyut Paul and Eduardo Sontag, "Computationally efficient measure of topological redundancy of biological and social networks", *Physical Review E* 84 (2011), 036117, <https://doi.org/10.1103/physreve.84.036117>. Preprint version: arXiv:1108.6113 (2011), Section III (network model), Section IV.B (computation of the redundancy measure, running time and approximation guarantee, performance in practice), <https://doi.org/10.48550/arXiv.1108.6113>.
