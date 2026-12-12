# Maruyama and Kimura's effective population size under frequent local extinction and recolonization

When subpopulations frequently go extinct and are recolonised, species-wide neutral diversity corresponds to an effective size far below the census size; without extinction the diploid island model with migration gives $N_e = nN$.

First consider a species of $n$ haploid asexual lines with harmonic mean line size $N$, each line going extinct at rate $\lambda$ and being replaced from an extant line, with neutral mutation at rate $v$ under the infinite-alleles model; let $H$ be the equilibrium genetic diversity, $1$ minus the sum of squared allele frequencies. Then consider a diploid species of $n$ colonies of $N$ individuals with island migration at rate $m$ in addition to colony extinction at rate $\lambda$ and recolonisation.

**Theorem (Maruyama and Kimura, 1980).** For the haploid lines, with $n$ large,

$$
H = \frac{2N_ev}{1 + 2N_ev},
$$

where $N_e$ is an explicit function of $N$, $n$ and $\lambda$ given in the source for the regime of frequent line extinction that it treats; no statement is made at $\lambda = 0$, where isolated lines exchange no genes. For the diploid island model with extinction and recolonisation the equilibrium diversity again defines an explicit effective size, equal to $nN$ when no colony extinctions occur, and greatly reduced compared with $nN$ when the extinction rate $\lambda$ is much larger than the migration rate $m$; a stepping-stone recolonisation scheme is treated similarly. The reduction is a property of this turnover model and regime, not a universal bound for subdivided populations.

## Depends on

- [Effective size of the finite island model](../../population-genetics/wright-s-island-model/effective-size-of-the-finite-island-model.md)
- [Limit $\theta/(1+\theta)$ of the equilibrium heterozygosity](../../population-genetics/allelic-diversity-and-sampling-formulas/infinite-alleles-model-and-homozygosity/tendsto-one-sub-eq-homozygosity.md)

## Proof depends on

- [Identity-by-descent recursion of the finite island model](../../population-genetics/wright-s-island-model/identity-recursion-of-the-finite-island-model.md)
- [Distribution of the pairwise coalescence time in the island model](../../coalescent-theory/structured-coalescent/island-coalescence-time-distribution.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The haploid-line model with random line extinction and replacement, and the recursions for identity probabilities within and between lines.
2. Equilibrium identity under the infinite neutral alleles model and the definition of the effective size through $H = 2N_ev/(1+2N_ev)$.
3. The diploid island model with migration, extinction and recolonisation, its explicit effective size, and the regime of frequent extinction relative to migration.

## Sources

- [Maruyama and Kimura, *Genetic variability and effective population size when local extinction and recolonization of subpopulations are frequent*, Proceedings of the National Academy of Sciences (1980)](https://doi.org/10.1073/pnas.77.11.6710)
