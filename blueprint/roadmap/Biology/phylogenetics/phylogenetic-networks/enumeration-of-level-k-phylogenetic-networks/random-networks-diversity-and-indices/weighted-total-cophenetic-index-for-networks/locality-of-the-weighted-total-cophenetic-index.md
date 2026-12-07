# Locality of the weighted total cophenetic index

This page asks how the weighted total cophenetic index of a phylogenetic level-1 network changes when the part of the network that hangs at one relevant vertex is replaced by another level-1 network on the same leaves.

**Setting.** Let $N$ be a rooted phylogenetic network on $n$ leaves with root $\rho_N$. A vertex $u$ lies *below* a vertex $v$ if there is a directed path from $v$ to $u$, and then $u$ is a *descendant* of $v$. For a vertex $v$, let $\mathrm{child}^*_N(v)$ be the set of children of $v$ that do not lie in a non-trivial block $B$ (a biconnected component with a cycle) containing $v$ as a non-root vertex, $v \in V(B) \setminus \{\rho_B\}$. Here the root $\rho_B$ of $B$ is the unique vertex of $B$ that every vertex of $B$ lies below or equals. A vertex $v$ is *relevant* if $|\mathrm{child}^*_N(v)| > 1$, and $\mathring V_N$ is the set of relevant vertices. For a non-trivial block $B$ with root $\rho_B$, let $\kappa_v$ be the number of vertices of $B$ below or equal to $v$ and define the block weight

$$\omega(B) = \sum_{v \in V(B) \setminus \{\rho_B\}} \binom{\kappa_v}{2}.$$

Fix $0 \le \epsilon \le 2$. Each vertex $v$ gets weight $\phi_N(v) = 1$ if $v$ roots no non-trivial block and $\phi_N(v) = \epsilon + \sum_{B : \rho_B = v} \omega(B)$ otherwise. Let $L_N(v)$ be the set of leaves below $v$. The weighted partial and total cophenetic indices are

$$\Phi^*(N) = \sum_{v \in \mathring V_N \setminus \{\rho_N\}} \phi_N(v) \binom{|L_N(v)|}{2}, \qquad \Phi^{**}(N) = \Phi^*(N) + \phi_N(\rho_N)\binom{n}{2}.$$

For any network $M$, the quantities $\mathring V_M$, $\phi_M$, $L_M$, $\Phi^*(M)$ and $\Phi^{**}(M)$ are defined in the same way with $M$ in place of $N$. A network is *level-1* if each non-trivial block contains exactly one reticulation vertex, which is a vertex of in-degree greater than 1.

For a vertex $v$, let $N(v)$ be the subnetwork rooted at $v$, induced by $v$ and its descendants. Let $\partial N(v)$ be the subnetwork $N(v)$ if $v$ lies in no non-trivial block or is the root of every non-trivial block containing it. Otherwise, $v$ lies in a non-trivial block $B$ (unique) with $v \ne \rho_B$, and $\partial N(v)$ is the subgraph induced by the descendants $u$ of $v$ that descend from no vertex $w \in B$ strictly below $v$. The network $N'$ obtained by *replacing* $\partial N(v)$ by a network $\tilde N$ with root $\rho_{\tilde N}$ results from removing the vertices of $\partial N(v)$ other than $v$, with their incident arcs, and then identifying $\rho_{\tilde N}$ with $v$.

**Theorem.** If $N$ is a phylogenetic level-1 network, $v$ a relevant vertex, and $N'$ is obtained by replacing $\partial N(v)$ by a phylogenetic level-1 network $\tilde N$ on the same leaves, then

$$\Phi^{**}(N) - \Phi^{**}(N') = \big(\Phi^*(\partial N(v)) - \Phi^*(\tilde N)\big) + \big(\phi_N(v) - \phi_{N'}(\rho_{\tilde N})\big)\binom{|L_N(v)|}{2}.$$

## Expansion

Locality follows from a decomposition of a level-1 network into relevant parts glued at relevant vertices.

## Sources

- Linda Knüver, Mareike Fischer, Marc Hellmuth and Kristina Wicke, "The weighted total cophenetic index: A novel balance index for phylogenetic networks", Discrete Applied Mathematics 359 (2024), 89–142, <https://doi.org/10.1016/j.dam.2024.07.037>; numbering as in arXiv:2307.08654v2: Theorems C.3–C.4.
