# Pannell and Charlesworth's coalescent theory of neutral diversity in metapopulations with recurrent extinction and recolonization

In a metapopulation with recurrent local extinction and recolonisation, mean coalescence times within and between demes solve explicit linear equations, showing how turnover reduces both local and species-wide diversity.

Consider a metapopulation of $D$ demes of $N$ diploids with migration rate $m$, in which each deme goes extinct with probability $e$ per generation and is recolonised by $k$ founders drawn either from a single deme (propagule pool) or from the whole metapopulation (migrant pool). Let $\bar T_0$ and $\bar T_1$ be the mean coalescence times of two genes from the same and from different demes at stationarity, with nucleotide diversities $\pi_S = \theta\bar T_0$ and $\pi_T = \theta\bar T$ for the mean $\bar T$ over the whole metapopulation.

**Theorem (Pannell and Charlesworth, 1999).** $(\bar T_0, \bar T_1)$ is the unique solution of an explicit pair of linear first-step equations whose coefficients are functions of $N$, $m$, $e$, $k$ and the colonisation mode, and

$$
F_{ST} = \frac{\bar T - \bar T_0}{\bar T}, \qquad N_e^{\mathrm{meta}} = \frac{\bar T}{2}
$$

(in generations, for diploids) are therefore explicit. Population turnover reduces $\pi_S$ and $\pi_T$, can make $N_e^{\mathrm{meta}}$ much smaller than the census size $DN$, and increases or decreases $F_{ST}$ according to the colonisation mode and the number of colonists relative to migrants.

## Depends on

- [Identity-by-descent recursion of the finite island model](../../../population-genetics/wright-s-island-model/identity-recursion-of-the-finite-island-model.md)
- [Closed-form mean coalescence times in the island model](../../../coalescent-theory/structured-coalescent/mean-coalescence-time.md)

## Proof depends on

- [Scattering and collecting phases of the many-demes coalescent](../../../coalescent-theory/structured-coalescent/many-demes-scattering-collecting-phases.md)
- [Distribution of the pairwise coalescence time in the island model](../../../coalescent-theory/structured-coalescent/island-coalescence-time-distribution.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Metapopulation model with extinction, colonisation and migration and its backward lineage dynamics.
2. First-step equations for mean coalescence times within and between demes under each colonisation mode.
3. Expected diversity, $F_{ST}$ and metapopulation effective size as functions of the turnover parameters.

## Sources

- [Pannell and Charlesworth, *Neutral genetic diversity in a metapopulation with recurrent local extinction and recolonization*, Evolution (1999)](https://doi.org/10.1111/j.1558-5646.1999.tb05362.x)
