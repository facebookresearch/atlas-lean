# Computing the weighted total cophenetic index

This page asks how fast the weighted total cophenetic index of a rooted phylogenetic network can be computed, both for level-1 networks and for general networks.

**Setting.** Let $N = (V, E)$ be a rooted phylogenetic network on $n$ leaves with vertex set $V$, arc set $E$ and root $\rho_N$. A vertex $u$ lies *below* a vertex $v$ if there is a directed path from $v$ to $u$. For a vertex $v$, let $\mathrm{child}^*_N(v)$ be the set of children of $v$ that do not lie in a non-trivial block $B$ (a biconnected component with a cycle) containing $v$ as a non-root vertex, $v \in V(B) \setminus \{\rho_B\}$. Here the root $\rho_B$ of $B$ is the unique vertex of $B$ that every vertex of $B$ lies below or equals. A vertex $v$ is *relevant* if $|\mathrm{child}^*_N(v)| > 1$, and $\mathring V_N$ is the set of relevant vertices. For a non-trivial block $B$ with root $\rho_B$, let $\kappa_v$ be the number of vertices of $B$ below or equal to $v$ and define the block weight

$$\omega(B) = \sum_{v \in V(B) \setminus \{\rho_B\}} \binom{\kappa_v}{2}.$$

Fix $0 \le \epsilon \le 2$. Each vertex $v$ gets weight $\phi(v) = 1$ if $v$ roots no non-trivial block and $\phi(v) = \epsilon + \sum_{B : \rho_B = v} \omega(B)$ otherwise. Let $L_N(v)$ be the set of leaves below $v$. The weighted total cophenetic index is

$$\Phi^{**}(N) = \sum_{v \in \mathring V_N \setminus \{\rho_N\}} \phi(v) \binom{|L_N(v)|}{2} + \phi(\rho_N)\binom{n}{2}.$$

The network $N$ is *level-1* if each non-trivial block contains exactly one reticulation vertex, which is a vertex of in-degree greater than 1. Linear time means time $O(|V| + |E|)$.

**Proposition.** For a rooted phylogenetic network $N = (V, E)$, $\Phi^{**}$ is computable in linear time on level-1 networks and in $O(|V|^2 + |V||E|)$ time in general.

## Expansion

The linear-time algorithm is the dynamic program given by a decomposition of a level-1 network into relevant parts glued at relevant vertices.

## Sources

- Linda Knüver, Mareike Fischer, Marc Hellmuth and Kristina Wicke, "The weighted total cophenetic index: A novel balance index for phylogenetic networks", Discrete Applied Mathematics 359 (2024), 89–142, <https://doi.org/10.1016/j.dam.2024.07.037>; numbering as in arXiv:2307.08654v2: Proposition B.9.
