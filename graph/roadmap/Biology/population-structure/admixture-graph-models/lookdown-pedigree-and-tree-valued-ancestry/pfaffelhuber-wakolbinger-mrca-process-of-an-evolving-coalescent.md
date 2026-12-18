# Pfaffelhuber and Wakolbinger's process of most recent common ancestors in an evolving coalescent

In the evolving genealogy of a large neutral population, the times at which the most recent common ancestor of the whole population changes form a stationary point process with explicit structure.

Consider the evolving genealogy of an infinitely large neutral population described by the lookdown construction of Kingman's coalescent, with pair-coalescence rate $1$ backward in time. For $t \in \mathbb R$ let $A_t$ be the time back to the most recent common ancestor of the population alive at time $t$, and let $\mathcal J$ be the set of times at which the most recent common ancestor changes.

**Theorem (Pfaffelhuber and Wakolbinger, 2006).** $\mathcal J$ is a stationary point process on $\mathbb R$, $A_t$ increases at unit speed between points of $\mathcal J$ and jumps down at them, the marginal law of $A_t$ is that of the time to the most recent common ancestor of Kingman's coalescent from infinitely many lineages, with

$$
\mathbb E[A_t] = 2,
$$

and the intensity of $\mathcal J$ and the law of the inter-jump times are given explicitly. A change of the most recent common ancestor occurs exactly when one of the two subfamilies descending from the current root split dies out, which links $\mathcal J$ to fixation in the Wright-Fisher diffusion.

## Depends on

- [The lookdown construction: almost-sure path convergence to the Fleming–Viot process](../../../population-genetics/diffusion-theory/fleming-viot-processes/fleming-viot-duality-and-lookdown/lookdown-construction.md)
- [Kingman's coalescent comes down from infinity](../../../coalescent-theory/partition-valued-kingman-coalescent/kingman-s-coalescent-comes-down-from-infinity.md)

## Proof depends on

- [Time to the most recent common ancestor](../../../coalescent-theory/kingman-s-coalescent-and-watterson-s-estimator/tmrca.md)
- [The first n lookdown levels have Kingman's coalescent as genealogy](../../../coalescent-theory/coalescents/finite-level-lookdown-chain-and-its-embedded-lam.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The lookdown construction of the evolving Kingman genealogy.
2. Characterisation of MRCA changes through extinction of one of the two oldest families, governed by Wright-Fisher diffusions.
3. Stationarity of the jump process, the marginal law of $A_t$ and the explicit inter-jump law.

## Sources

- [Pfaffelhuber and Wakolbinger, *The process of most recent common ancestors in an evolving coalescent*, Stochastic Processes and their Applications (2006)](https://doi.org/10.1016/j.spa.2006.04.015)
