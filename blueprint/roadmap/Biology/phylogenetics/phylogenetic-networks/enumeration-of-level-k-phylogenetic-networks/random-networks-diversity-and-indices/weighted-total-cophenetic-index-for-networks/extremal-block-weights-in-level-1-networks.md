# Extremal block weights in level-1 networks

This page asks how small and how large the weight of one non-trivial block of a phylogenetic level-1 network can be, given the number of vertices of the block. It also asks which block shapes reach these extremes.

**Setting.** Let $N$ be a rooted phylogenetic network. A vertex $u$ lies *below* a vertex $v$ if there is a directed path from $v$ to $u$. A *block* is a maximal biconnected subgraph, and it is *non-trivial* if it contains an (undirected) cycle. Each non-trivial block $B$ has a unique root $\rho_B$, the vertex of $B$ that every vertex of $B$ lies below or equals. The network $N$ is *level-1* if each non-trivial block contains exactly one reticulation vertex, which is a vertex of in-degree greater than 1. In a level-1 network each non-trivial block $B$ has a unique lowest vertex $\eta_B$; let $V^-(B) = V(B) \setminus \{\rho_B, \eta_B\}$. For $v \in V(B)$, let $\kappa_v$ be the number of vertices of $B$ below or equal to $v$, and define the block weight

$$\omega(B) = \sum_{v \in V(B) \setminus \{\rho_B\}} \binom{\kappa_v}{2}.$$

A $\rho_B\eta_B$-path is a directed path from $\rho_B$ to $\eta_B$. Such paths are internally vertex-disjoint if they share no vertex other than their ends. A block with $m$ vertices is a *lantern* if it consists of $m - 2$ internally vertex-disjoint $\rho_B\eta_B$-paths each containing exactly one vertex of $V^-(B)$, possibly together with the arc $(\rho_B, \eta_B)$. It is a *crescent* if, with $V^-(B) = \{v_1, \dots, v_{m-2}\}$, it contains the Hamiltonian path $(\rho_B, v_1, \dots, v_{m-2}, \eta_B)$ and the shortcut $(\rho_B, \eta_B)$, all other arcs being of the form $(v_i, \eta_B)$.

**Proposition.** Let $N$ be a phylogenetic level-1 network. For a non-trivial block $B$ with $m$ vertices of a level-1 network, $m - 2 \le \omega(B) \le \binom{m}{3}$; the lower bound is attained exactly by lanterns and the upper exactly by crescents.

## Expansion

The block weight is the classical total cophenetic index of the block with one pendant leaf added at each vertex, so $\omega$ measures the internal balance of a reticulation cycle without reference to its surroundings.

## Sources

- Linda Knüver, Mareike Fischer, Marc Hellmuth and Kristina Wicke, "The weighted total cophenetic index: A novel balance index for phylogenetic networks", Discrete Applied Mathematics 359 (2024), 89–142, <https://doi.org/10.1016/j.dam.2024.07.037>; numbering as in arXiv:2307.08654v2: Proposition D.3.
