# Nei's standard genetic distance and its linear increase with divergence time

Nei's standard genetic distance $D = -\ln I$ between two populations at mutation-drift equilibrium increases linearly with the time since they split.

Let two populations of equal constant size split $t$ generations ago from an ancestral population at mutation-drift equilibrium under the infinite-alleles model with mutation probability $\alpha \in (0,1)$ per locus per generation. Let $J_X$ and $J_Y$ be the probabilities that two genes drawn from the same population are identical in allelic state, $J_{XY}$ the probability for one gene from each population, $I = J_{XY}/\sqrt{J_XJ_Y}$ the normalised identity and $D = -\ln I$.

**Theorem (Nei, 1972).** If $J_X$ and $J_Y$ remain at their common equilibrium value, then $J_{XY}(t) = (1-\alpha)^{2t}J_X$ and

$$
D(t) = -2t\ln(1-\alpha) = 2\alpha t + O(\alpha^2 t).
$$

Thus $D$ grows linearly with divergence time and estimates the accumulated number of allelic substitutions per locus in the two lineages; identities averaged over loci with different rates give the corresponding average.

## Depends on

- [Heterozygosity of a Wright–Fisher state](../../../population-genetics/wright-fisher-markov-chain/heterozygosity.md)
- [Limit $\theta/(1+\theta)$ of the equilibrium heterozygosity](../../../population-genetics/allelic-diversity-and-sampling-formulas/infinite-alleles-model-and-homozygosity/tendsto-one-sub-eq-homozygosity.md)

## Proof depends on

- [Geometric decay of heterozygosity under Wright–Fisher drift](../../../population-genetics/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Gene identity probabilities within and between populations and the definitions of $I$ and $D$.
2. Recursion $J_{XY}(t+1) = (1-\alpha)^2J_{XY}(t)$, since drift does not change the between-population identity, and stationarity of $J_X, J_Y$.
3. Linearity of $D$ in $t$ and its interpretation as a substitution count.

## Sources

- [Nei, *Genetic Distance between Populations*, The American Naturalist (1972)](https://doi.org/10.1086/282771)
