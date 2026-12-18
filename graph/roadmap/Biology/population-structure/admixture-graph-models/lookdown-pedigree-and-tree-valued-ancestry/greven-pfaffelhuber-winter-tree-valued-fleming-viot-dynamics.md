# Greven-Pfaffelhuber-Winter well-posedness of tree-valued Fleming-Viot dynamics

The tree-valued Fleming-Viot process, describing the evolving genealogy of a neutral resampling population as an ultrametric measure space, is well posed, is the Skorokhod limit of tree-valued Moran dynamics with converging initial states, and is ergodic.

Let $\mathbb U$ be the space of isometry classes of ultrametric measure spaces with the Gromov-weak topology, and let polynomials be functions $\Phi(\mathcal U) = \int \phi\bigl((r(x_i,x_j))_{i,j \le n}\bigr)\,\mu^{\otimes n}(dx)$ for $\mathcal U = (U, r, \mu)$ and smooth $\phi$. The tree-valued Fleming-Viot generator acts on polynomials by growing all distances at unit speed and replacing one sampled point by a copy of another at rate $\gamma \gt 0$ per pair.

**Theorem (Greven, Pfaffelhuber and Winter, 2013).** The martingale problem for this generator on polynomials is well posed; its solution $(\mathcal U_t)$ has continuous paths; if the tree-valued Moran dynamics $\mathcal U^N$ of population size $N$ satisfy $\mathcal U^N_0 \Rightarrow \mathcal U_0$ in the Gromov-weak topology, then $\mathcal U^N \Rightarrow \mathcal U$ weakly in the Skorokhod topology on $D_{\mathbb U}([0,\infty))$ (Theorem 2); and the solution has a unique invariant law, the law of the Kingman measure tree $\mathcal U_\infty$, with

$$
\mathcal U_t \xrightarrow{\ d\ } \mathcal U_\infty \quad (t \to \infty)
$$

from every initial state.

## Depends on

- [Rate matrix of Kingman's partition-valued coalescent](../../../coalescent-theory/partition-valued-kingman-coalescent/partition-rate.md)
- [Kingman's coalescent comes down from infinity](../../../coalescent-theory/partition-valued-kingman-coalescent/kingman-s-coalescent-comes-down-from-infinity.md)

## Proof depends on

- [Uniqueness for martingale problems by duality](../../../../Probability/markov-chains/martingale-problems/uniqueness-of-martingale-problems-by-duality.md)
- [Uniqueness of one-time marginals implies uniqueness of finite-dimensional distributions for martingale problems](../../../../Probability/markov-chains/martingale-problems/from-one-time-marginal-uniqueness-to-fdd-uniquen.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The space of ultrametric measure spaces and polynomial test functions of distance matrices.
2. Uniqueness: the duality with the tree-valued Kingman coalescent (Proposition 4.1) gives uniqueness of one-dimensional distributions, hence of the martingale problem (as in Ethier and Kurtz, Theorem 4.4.2).
3. Existence and Moran convergence (Section 8): generator convergence (Proposition 5.3) shows that limit points solve the martingale problem (Ethier and Kurtz, Lemma 4.5.1), and tightness follows from the compact containment condition (Propositions 6.8 and 2.22 with Ethier and Kurtz, Remark 4.5.2); then path continuity and convergence to the Kingman measure tree (Theorem 3).

## Sources

- [Greven, Pfaffelhuber and Winter, *Tree-valued resampling dynamics Martingale problems and applications*, Probability Theory and Related Fields (2013)](https://doi.org/10.1007/s00440-012-0413-8)
