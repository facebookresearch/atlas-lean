# Weighted total cophenetic index of a network

This page defines a balance index for rooted phylogenetic networks that extends the total cophenetic index of trees. It weights each relevant vertex by the non-trivial blocks that the vertex roots.

**Setting.** Let $N$ be a rooted phylogenetic network on $n$ leaves with root $\rho_N$. A vertex $u$ lies *below* a vertex $v$ if there is a directed path from $v$ to $u$. For a vertex $v$, let $\mathrm{child}^*_N(v)$ be the set of children of $v$ that do not lie in a non-trivial block $B$ (a biconnected component with a cycle) containing $v$ as a non-root vertex, $v \in V(B) \setminus \{\rho_B\}$. Here the root $\rho_B$ of $B$ is the unique vertex of $B$ that every vertex of $B$ lies below or equals. A vertex $v$ is *relevant* if $|\mathrm{child}^*_N(v)| > 1$, and $\mathring V_N$ is the set of relevant vertices. For a non-trivial block $B$ with root $\rho_B$, let $\kappa_v$ be the number of vertices of $B$ below or equal to $v$ and define the block weight

$$\omega(B) = \sum_{v \in V(B) \setminus \{\rho_B\}} \binom{\kappa_v}{2}.$$

Fix $0 \le \epsilon \le 2$. Each vertex $v$ gets weight $\phi(v) = 1$ if $v$ roots no non-trivial block and $\phi(v) = \epsilon + \sum_{B : \rho_B = v} \omega(B)$ otherwise.

**Definition.** The weighted partial cophenetic index and the weighted total cophenetic index are

$$\Phi^*(N) = \sum_{v \in \mathring V_N \setminus \{\rho_N\}} \phi(v) \binom{|L_N(v)|}{2}, \qquad \Phi^{**}(N) = \Phi^*(N) + \phi(\rho_N)\binom{n}{2},$$

where $L_N(v)$ is the set of leaves below $v$. On trees $\Phi^{**}(T) - \binom{n}{2}$ is the classical total cophenetic index.

## Expansion

The block weight is the classical total cophenetic index of the block with one pendant leaf added at each vertex, so $\omega$ measures the internal balance of a reticulation cycle without reference to its surroundings. Plain $\Phi$ ignores shortcuts and blocks hanging at the root, so very different networks collide. Weighting the roots of blocks by $\omega(B) + \epsilon$ separates them, and $\epsilon > 0$ separates a triangle root ($\omega = 1$) from an ordinary tree vertex.

## Sources

- Linda Knüver, Mareike Fischer, Marc Hellmuth and Kristina Wicke, "The weighted total cophenetic index: A novel balance index for phylogenetic networks", Discrete Applied Mathematics 359 (2024), 89–142, <https://doi.org/10.1016/j.dam.2024.07.037>; numbering as in arXiv:2307.08654v2: Definition B.5.
