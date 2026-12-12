# Wilkinson-Herbots's genealogy and subpopulation differentiation theorems for general structure models

In the circular stepping-stone model, the mean coalescence time of two genes $d$ steps apart is $D + d(D-d)/(2M)$, which gives explicit differentiation measures as functions of distance.

Let $D \ge 2$ demes of equal size be arranged on a circle. In the structured coalescent, each lineage migrates to each of its two neighbouring demes at rate $M/2$, with $M \gt 0$, and two lineages in the same deme coalesce at rate $1$ (time measured in units of the deme's coalescent time scale). Let $T_d$ be the coalescence time of two genes sampled in demes at circular distance $d \in \{0,\dots,\lfloor D/2\rfloor\}$.

**Theorem (Wilkinson-Herbots, 1998).** The Laplace transforms of $T_d$ are explicit, and in particular

$$
\mathbb E[T_d] = D + \frac{d(D-d)}{2M}.
$$

Hence $\mathbb E[T_0] = D$ does not depend on $M$, in accordance with the invariance of the mean within-deme coalescence time under conservative migration, and the coalescent differentiation measure $F_{ST} = (\bar T - \mathbb E[T_0])/\bar T$, with $\bar T$ the mean over two distinct sampled genes from the whole population, is explicit; analogous formulas hold for the linear and two-dimensional stepping-stone models and for unequal deme sizes.

## Depends on

- [Size-weighted within-deme coalescence-time invariance](../../../coalescent-theory/structured-coalescent/strobeck-nagylaki-invariance-size-weighted-mean.md)
- [Identity by descent in the one-dimensional stepping-stone model](../../../population-genetics/wright-s-island-model/geographically-structured-populations/one-dimensional-stepping-stone-identity-by-descent.md)

## Proof depends on

- [Structured coalescent for n lineages with a general migration matrix](../../../coalescent-theory/structured-coalescent/structured-coalescent-for-n-lineages-with-a-gene.md)
- [Distribution of the pairwise coalescence time in the island model](../../../coalescent-theory/structured-coalescent/island-coalescence-time-distribution.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Pairwise structured coalescent and first-step equations for coalescence-time Laplace transforms.
2. Reduction to the separation random walk on the cycle with jump rate $M$ in each direction and its hitting times $d(D-d)/(2M)$.
3. Explicit means and $F_{ST}$ for stepping-stone models and their dependence on distance.

## Sources

- [Wilkinson-Herbots, *Genealogy and subpopulation differentiation under various models of population structure*, Journal of Mathematical Biology (1998)](https://doi.org/10.1007/s002850050140)
