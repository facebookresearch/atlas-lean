# Pfaffelhuber-Wakolbinger-Weisshaupt fluctuations of the tree length of an evolving coalescent

For the evolving genealogy of a neutral population, the total tree length of $n$ individuals minus $2\log n$ converges to a stationary process with scaled Gumbel marginals.

Consider the evolving genealogy of an infinitely large neutral population via the lookdown construction of Kingman's coalescent with pair-coalescence rate $1$. For $n \ge 2$ and $t \in \mathbb R$, let $L_n(t)$ be the total branch length of the genealogy of the individuals at levels $1,\dots,n$ alive at time $t$.

**Theorem (Pfaffelhuber, Wakolbinger and Weisshaupt, 2011).** As $n \to \infty$, the processes $(L_n(t) - 2\log n)_{t \in \mathbb R}$ converge in finite-dimensional distributions, and in a Skorokhod-type topology on compact time intervals, to a stationary process $(\mathcal L(t))_{t \in \mathbb R}$ with càdlàg paths and marginals

$$
\mathcal L(t) \overset{d}{=} 2G, \qquad P(G \le x) = \exp(-e^{-x}),
$$

which is described explicitly through the lookdown construction; its jumps occur at the times when the most recent common ancestor changes.

## Depends on

- [Law of the total branch length of Kingman's coalescent](../../../coalescent-theory/kingman-s-coalescent-and-watterson-s-estimator/law-of-the-total-branch-length-of-kingman-s-coal.md)
- [The lookdown construction: almost-sure path convergence to the Fleming–Viot process](../../../population-genetics/diffusion-theory/fleming-viot-processes/fleming-viot-duality-and-lookdown/lookdown-construction.md)

## Proof depends on

- [The first n lookdown levels have Kingman's coalescent as genealogy](../../../coalescent-theory/coalescents/finite-level-lookdown-chain-and-its-embedded-lam.md)
- [Martingale central limit theorem for bounded increments](../../../../Probability/central-limit-theorems/martingale-central-limit-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Evolving Kingman genealogy via the lookdown construction and the tree-length process.
2. Decomposition of tree length into contributions of levels and convergence of finite-dimensional distributions.
3. Tightness and identification of the stationary limit process with scaled Gumbel marginals.

## Sources

- [Pfaffelhuber, Wakolbinger and Weisshaupt, *The tree length of an evolving coalescent*, Probability Theory and Related Fields (2011)](https://doi.org/10.1007/s00440-010-0307-6)
