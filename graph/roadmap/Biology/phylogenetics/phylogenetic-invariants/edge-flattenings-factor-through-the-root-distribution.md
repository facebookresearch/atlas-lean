# Edge flattenings of the general Markov model factor through the root distribution

Let $T$ be a tree with $n \ge 3$ leaves $a_1, \dots, a_n$, let $e$ be an edge of $T$, and order the leaves so that $e$ induces the split $\{a_1, \dots, a_k\} \mid \{a_{k+1}, \dots, a_n\}$. Root $T$ at a vertex $r$ of $e$ and let $P$ be the [leaf distribution](general-markov-flattening/leaf-dist.md) of the $\kappa$-state general Markov model on $T$ with stochastic parameters: a root distribution $\pi_r$ and a Markov matrix on each edge. Let $\mathrm{Flat}_e(P)$ be the [flattening](general-markov-flattening/flatten.md) of $P$ along the split, the $\kappa^k \times \kappa^{n-k}$ matrix with entries $P(u_1, \dots, u_k, v_1, \dots, v_{n-k})$. Then

$$\mathrm{Flat}_e(P) = M_1^{\mathsf T}\operatorname{diag}(\pi_r)\,M_2$$

for some Markov matrices $M_1$ of size $\kappa \times \kappa^k$ and $M_2$ of size $\kappa \times \kappa^{n-k}$. In particular $\mathrm{Flat}_e(P)$ has [rank at most $\kappa$](general-markov-flattening/rank-flatten-leaf-dist-le.md).

## Depends on

- [Leaf distribution of the general Markov model](general-markov-flattening/leaf-dist.md)
- [Flattening along a split](general-markov-flattening/flatten.md)

## Proof depends on

None.

## Sources

- E. S. Allman and J. A. Rhodes, Phylogenetic ideals and varieties for the general Markov model, Adv. Appl. Math. 40 (2008), 127–148. <https://doi.org/10.1016/j.aam.2006.10.002> Section 4 ("Flattenings and phylogenetic invariants"): with the root at a vertex of $e$, the flattening is the joint distribution of a coarser model with one hidden $\kappa$-state node and two observed nodes with $\kappa^k$ and $\kappa^{n-k}$ states, so that $\mathrm{Flat}_e(P) = M_1^{\mathsf T}\operatorname{diag}(\pi_r)M_2$ with $M_1$, $M_2$ Markov matrices, and $\mathrm{Flat}_e(P)$ has rank at most $\kappa$.
