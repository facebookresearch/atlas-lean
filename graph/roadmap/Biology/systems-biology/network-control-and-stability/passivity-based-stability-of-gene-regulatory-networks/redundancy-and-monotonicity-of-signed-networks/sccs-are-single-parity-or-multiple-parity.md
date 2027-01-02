# SCCs are single-parity or multiple-parity

This page is about the parity structure of paths inside a strongly connected component of a signed directed network. For two vertices of such a component, which parities do the paths between them have?

**Signed network model.** A cellular signaling, transcriptional or metabolic network is a directed graph $G = (V,E,w)$ with edge signs $w:E\to\{-1,+1\}$ (activation or inhibition). The parity of a path $P$ is $\prod_{e\in P} w(e)$. An unsigned network, such as a social network, is the case $w\equiv 1$.

**Strongly connected components.** A strongly connected component (SCC) of $G$ is a maximal set $V_1\subseteq V$ such that for any two vertices $u,v\in V_1$ the graph $G$ contains a path from $u$ to $v$. The component is the subgraph $(V_1,E_1)$ with $E_1=(V_1\times V_1)\cap E$, and a path in the component uses only edges of $E_1$.

**Lemma.** Every strongly connected component is either single-parity (between any two of its vertices, paths of exactly one parity exist) or multiple-parity (both parities exist), where the paths are taken in the component $(V_1,E_1)$.

## Sources

- Réka Albert, Bhaskar DasGupta, Rashmi Hegde, Gowri Sangeetha Sivanathan, Anthony Gitter, Gamze Gürsoy, Pradyut Paul and Eduardo Sontag, "Computationally efficient measure of topological redundancy of biological and social networks", *Physical Review E* 84 (2011), 036117, <https://doi.org/10.1103/physreve.84.036117>. Preprint version: arXiv:1108.6113 (2011), Section III (network model), Section IV (computation of the redundancy measure, classification of strongly connected components), <https://doi.org/10.48550/arXiv.1108.6113>.
