# Griffing's transient response to selection from additive-by-additive epistasis

Under truncation selection with additive-by-additive epistasis, part of the response is transient: the epistatic contribution decays geometrically with the recombination fraction once selection stops, while only the additive part is permanent.

Let a random-mating, linkage-equilibrium population carry a trait with additive variance $\sigma_A^2$, additive-by-additive variance $\sigma_{AA}^2$ arising from pairs of loci at recombination fraction $c\in[0,\tfrac12]$, no dominance, phenotypic variance $\sigma_P^2>0$, and let one generation of truncation selection have selection differential $S$; assume joint normality of phenotype and genotypic components (infinitesimal limit).

**Theorem (Griffing, 1960).** Under the hypotheses above, the mean genotypic value $\tau\ge1$ generations after the selected generation (with random mating and no further selection) exceeds the original mean by

$$
R_\tau=\frac{\sigma_A^2}{\sigma_P^2}\,S+\frac{\sigma_{AA}^2}{2\sigma_P^2}\,S\,(1-c)^{\tau-1}.
$$

For unlinked loci ($c=\tfrac12$) the epistatic part halves every generation; for $c=0$ it behaves as additive variance of the joint two-locus haplotype.

## Depends on

None.

## Proof depends on

- [Breeder's equation](../../breeder-s-equation/response-eq.md)
- [Cockerham–Kempthorne variance components](../../covariance-between-relatives/cockerham-components.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-locus additive-by-additive model and its variance components.
2. Covariance of selected parents with offspring across generations under recombination.
3. Decomposition of response into a permanent additive part and a geometrically decaying epistatic part.

## Sources

- [B. Griffing, *Theoretical consequences of truncation selection based on the individual phenotype*, Australian Journal of Biological Sciences 13 (1960), 307-343](https://doi.org/10.1071/BI9600307)
- [B. Walsh and M. Lynch, Evolution and Selection of Quantitative Traits, Oxford University Press (2018)](https://doi.org/10.1093/oso/9780198830870.001.0001)
