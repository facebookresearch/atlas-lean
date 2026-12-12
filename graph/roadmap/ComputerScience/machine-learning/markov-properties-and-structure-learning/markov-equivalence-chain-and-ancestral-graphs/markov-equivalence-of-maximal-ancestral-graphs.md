# Markov equivalence of maximal ancestral graphs via colliders with order

Two maximal ancestral graphs are Markov equivalent exactly when they have the same skeleton and the same colliders with order, a set of colliders defined recursively along discriminating paths.

**Theorem (Ali–Richardson–Spirtes).** Let $G$ be a maximal ancestral graph. A path $u=\langle x,q_1,\dots,q_p,b,y\rangle$ with $p\ge1$ is a *discriminating path for* $b$ if $x$ and $y$ are non-adjacent and every $q_i$ is a collider on $u$ and a parent of $y$. Define the order of an unshielded collider (a triple $\langle a,b,c\rangle$ with $a\ast\!\!\to b\leftarrow\!\!\ast c$ and $a,c$ non-adjacent) to be $0$. Write $q_0=x$ and $q_{p+1}=b$. A collider triple $\langle q_p,b,y\rangle$ has order $k+1$ if it does not have order at most $k$ and there is a discriminating path $\langle x,q_1,\dots,q_p,b,y\rangle$ for $b$ such that each of the collider triples $\langle q_{i-1},q_i,q_{i+1}\rangle$, $1\le i\le p$, preceding $b$ on the path has order at most $k$. The *colliders with order* of $G$ are the collider triples having some finite order. Then two maximal ancestral graphs $G_1,G_2$ on the same vertex set are Markov equivalent (entail the same m-separations) if and only if they have the same skeleton and the same colliders with order.

## Expansion

Necessity: adjacent vertices are never m-separated, so the skeleton is determined, and an induction on order shows that whether a triple of order $k+1$ is a collider is determined by separation statements once the lower-order colliders preceding it are fixed. Sufficiency: m-connecting paths in one graph are transferred to the other by induction on order. A good expansion adds pages for discriminating paths, the recursive definition of order, and the transfer of m-connecting paths.

## Depends on

- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)
- [V-structure in a directed graph](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/is-vstructure.md)
- [Acyclic directed mixed graph](../../causal-inference/latent-projection-and-c-components/admg.md)

## Proof depends on

- [Verma–Pearl characterization of Markov equivalence for Bayesian networks](../verma-and-pearl-same-d-separations-give-the-same/markov-equivalent-iff-d-separated-iff.md)
- [V-structure in a directed graph](../../probabilistic-graphical-models/markov-equivalence-and-bayesian-network-scores/is-vstructure.md)
- [Every ancestral graph has a unique maximal supergraph with the same m-separations](ancestral-graphs-have-unique-maximal-supergraphs.md)

## Sources

- R. A. Ali, T. S. Richardson, P. Spirtes, *Markov equivalence for ancestral graphs*, The Annals of Statistics 37(5B):2808-2837, 2009. Section 3 (main theorem on colliders with order). <https://doi.org/10.1214/08-AOS626>
