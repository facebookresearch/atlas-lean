# Weighted total cophenetic index of a phylogenetic network

**Setting.** Let $N$ be a rooted phylogenetic network on $n$ leaves with root $\rho_N$. For a vertex $v$, let $\mathrm{child}^*_N(v)$ be the set of children of $v$ that do not lie in a non-trivial block $B$ (a biconnected component with a cycle) containing $v$ as a non-root vertex, $v \in V(B) \setminus \{\rho_B\}$. A vertex $v$ is *relevant* if $|\mathrm{child}^*_N(v)| > 1$, and $\mathring V_N$ is the set of relevant vertices. For a non-trivial block $B$ with root $\rho_B$, let $\kappa_v$ be the number of vertices of $B$ below or equal to $v$ and define the block weight

$$\omega(B) = \sum_{v \in V(B) \setminus \{\rho_B\}} \binom{\kappa_v}{2}.$$

Fix $0 \le \epsilon \le 2$. Each vertex $v$ gets weight $\phi(v) = 1$ if $v$ roots no non-trivial block and $\phi(v) = \epsilon + \sum_{B : \rho_B = v} \omega(B)$ otherwise.

**Definition.** The weighted partial cophenetic index and the weighted total cophenetic index are

$$\Phi^*(N) = \sum_{v \in \mathring V_N \setminus \{\rho_N\}} \phi(v) \binom{|L_N(v)|}{2}, \qquad \Phi^{**}(N) = \Phi^*(N) + \phi(\rho_N)\binom{n}{2},$$

where $L_N(v)$ is the set of leaves below $v$. On trees $\Phi^{**}(T) - \binom{n}{2}$ is the classical total cophenetic index.

**Properties.**

1. *Block weights.* In a level-1 network each non-trivial block $B$ has a unique lowest vertex $\eta_B$; let $V^-(B) = V(B) \setminus \{\rho_B, \eta_B\}$. A block with $m$ vertices is a *lantern* if it consists of $m - 2$ internally vertex-disjoint $\rho_B\eta_B$-paths each containing exactly one vertex of $V^-(B)$, possibly together with the arc $(\rho_B, \eta_B)$; it is a *crescent* if, with $V^-(B) = \{v_1, \dots, v_{m-2}\}$, it contains the Hamiltonian path $(\rho_B, v_1, \dots, v_{m-2}, \eta_B)$ and the shortcut $(\rho_B, \eta_B)$, all other arcs being of the form $(v_i, \eta_B)$. For a non-trivial block $B$ with $m$ vertices of a level-1 network, $m - 2 \le \omega(B) \le \binom{m}{3}$; the lower bound is attained exactly by lanterns and the upper exactly by crescents. In binary level-1 networks $\omega(B) \ge \binom{\lceil m/2\rceil + 1}{3} + \binom{\lfloor m/2 \rfloor + 1}{3}$, attained exactly by full-moon blocks (two internally disjoint paths of balanced length).
2. *Locality.* For a vertex $v$, let $\partial N(v)$ be the subnetwork $N(v)$ rooted at $v$ if $v$ lies in no non-trivial block or is the root of every non-trivial block containing it; otherwise, $v$ lies in a non-trivial block $B$ (unique) with $v \ne \rho_B$, and $\partial N(v)$ is the subgraph induced by the descendants $u$ of $v$ that descend from no vertex $w \in B$ strictly below $v$. If $N$ is a phylogenetic level-1 network, $v$ a relevant vertex, and $N'$ is obtained by replacing $\partial N(v)$ by a phylogenetic level-1 network $\tilde N$ on the same leaves, then

    $$\Phi^{**}(N) - \Phi^{**}(N') = \big(\Phi^*(\partial N(v)) - \Phi^*(\tilde N)\big) + \big(\phi_N(v) - \phi_{N'}(\rho_{\tilde N})\big)\binom{|L_N(v)|}{2}.$$

3. *Complexity.* $\Phi^{**}$ is computable in linear time on level-1 networks and in $O(|V|^2 + |V||E|)$ time in general.

## Expansion

The block weight is the classical total cophenetic index of the block with one pendant leaf added at each vertex, so $\omega$ measures the internal balance of a reticulation cycle without reference to its surroundings. Plain $\Phi$ ignores shortcuts and blocks hanging at the root, so very different networks collide. Weighting the roots of blocks by $\omega(B) + \epsilon$ separates them, and $\epsilon > 0$ separates a triangle root ($\omega = 1$) from an ordinary tree vertex. Locality follows from a decomposition of a level-1 network into relevant parts glued at relevant vertices, which also gives the dynamic program behind the linear-time algorithm.

The source also proves a recursion, $\Phi^{**}(N) = \sum_i \Phi^{**}(\partial N(v_i)) + \phi(\rho_N)\binom{n}{2}$ over the *relevant neighbours* $v_1, \dots, v_k$ of the root, a notion it defines through paths avoiding relevant vertices inside the blocks at the root; that recursion is not part of this statement.

## Sources

- Linda Knüver, Mareike Fischer, Marc Hellmuth and Kristina Wicke, "The weighted total cophenetic index: A novel balance index for phylogenetic networks", Discrete Applied Mathematics 359 (2024), 89–142, <https://doi.org/10.1016/j.dam.2024.07.037>; numbering as in arXiv:2307.08654v2: Definition B.5 ($\Phi^*$, $\Phi^{**}$), Proposition B.9, Theorems C.3–C.4, Propositions D.3 (level-1 networks) and D.5 (binary level-1 networks).
