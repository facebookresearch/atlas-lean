# The $(\kappa + 1) \times (\kappa + 1)$ minors of edge flattenings vanish

Let $T$ be a tree with $n \ge 3$ leaves $a_1, \dots, a_n$, let $e$ be an edge of $T$, and order the leaves so that $e$ induces the split $\{a_1, \dots, a_k\} \mid \{a_{k+1}, \dots, a_n\}$. Root $T$ at a vertex $r$ of $e$ and let $P$ be the [leaf distribution](general-markov-flattening/leaf-dist.md) of the $\kappa$-state general Markov model on $T$ with stochastic parameters: a root distribution $\pi_r$ and a Markov matrix on each edge. Let $\mathrm{Flat}_e(P)$ be the [flattening](general-markov-flattening/flatten.md) of $P$ along the split, the $\kappa^k \times \kappa^{n-k}$ matrix with entries $P(u_1, \dots, u_k, v_1, \dots, v_{n-k})$. Then every $(\kappa + 1) \times (\kappa + 1)$ minor of $\mathrm{Flat}_e(P)$ vanishes.

## Depends on

- [Leaf distribution of the general Markov model](general-markov-flattening/leaf-dist.md)
- [Flattening along a split](general-markov-flattening/flatten.md)

## Proof depends on

- [Edge flattenings of the general Markov model factor through the root distribution](edge-flattenings-factor-through-the-root-distribution.md)

## Sources

- E. S. Allman and J. A. Rhodes, Phylogenetic ideals and varieties for the general Markov model, Adv. Appl. Math. 40 (2008), 127–148. <https://doi.org/10.1016/j.aam.2006.10.002> Section 4: "As a result, all $(\kappa + 1) \times (\kappa + 1)$ minors of $\mathrm{Flat}_e(P)$ must vanish"; these minors over all edges of $T$ are the edge invariants of the tree.
