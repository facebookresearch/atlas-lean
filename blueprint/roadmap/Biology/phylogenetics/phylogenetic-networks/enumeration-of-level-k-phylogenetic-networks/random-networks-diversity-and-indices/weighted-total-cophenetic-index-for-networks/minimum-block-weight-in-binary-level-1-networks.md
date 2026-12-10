# Minimum block weight in binary level-1 networks

This page asks how small the weight of one non-trivial block of a binary phylogenetic level-1 network can be, given the number of vertices of the block. It also asks which block shape reaches this minimum.

**Setting.** Let $N$ be a rooted phylogenetic network. A vertex $u$ lies *below* a vertex $v$ if there is a directed path from $v$ to $u$. A *block* is a maximal biconnected subgraph, and it is *non-trivial* if it contains an (undirected) cycle. Each non-trivial block $B$ has a unique root $\rho_B$, the vertex of $B$ that every vertex of $B$ lies below or equals. The network $N$ is *level-1* if each non-trivial block contains exactly one reticulation vertex, which is a vertex of in-degree greater than 1. It is *binary* if every reticulation vertex has in-degree 2 and out-degree 1 and every other non-leaf vertex has out-degree 2. In a level-1 network each non-trivial block $B$ has a unique lowest vertex $\eta_B$. For $v \in V(B)$, let $\kappa_v$ be the number of vertices of $B$ below or equal to $v$, and define the block weight

$$\omega(B) = \sum_{v \in V(B) \setminus \{\rho_B\}} \binom{\kappa_v}{2}.$$

A $\rho_B\eta_B$-path is a directed path from $\rho_B$ to $\eta_B$. Such paths are internally vertex-disjoint if they share no vertex other than their ends. A non-trivial block $B$ with $m$ vertices is a *full-moon* if it consists of exactly two internally vertex-disjoint $\rho_B\eta_B$-paths, one containing $\lceil (m-2)/2 \rceil$ internal vertices and the other $\lfloor (m-2)/2 \rfloor$ internal vertices.

**Proposition.** Let $N$ be a binary phylogenetic level-1 network and let $B$ be a non-trivial block of $N$ with $m$ vertices. In binary level-1 networks $\omega(B) \ge \binom{\lceil m/2\rceil + 1}{3} + \binom{\lfloor m/2 \rfloor + 1}{3}$, attained exactly by full-moon blocks (two internally disjoint paths of balanced length).

## Expansion

The block weight is the classical total cophenetic index of the block with one pendant leaf added at each vertex, so $\omega$ measures the internal balance of a reticulation cycle without reference to its surroundings.

## Sources

- Linda Knüver, Mareike Fischer, Marc Hellmuth and Kristina Wicke, "The weighted total cophenetic index: A novel balance index for phylogenetic networks", Discrete Applied Mathematics 359 (2024), 89–142, <https://doi.org/10.1016/j.dam.2024.07.037>; numbering as in arXiv:2307.08654v2: Proposition D.5.
