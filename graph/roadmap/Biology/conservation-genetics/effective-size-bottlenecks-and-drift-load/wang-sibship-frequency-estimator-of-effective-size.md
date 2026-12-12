# Wang's sibship-frequency estimator of effective population size from a single sample

The effective size of the parental generation is determined by the probabilities that two offspring are full or half siblings, which yields an estimator of $N_e$ from sibships inferred in a single sample.

Consider a cohort of offspring produced by a parental generation with $N_m$ males and $N_f$ females mating under a given system (random mating, polygamy or monogamy), with arbitrary variance in family sizes. Let $Q_{FS}$ and $Q_{HS}$ be the probabilities that two randomly chosen offspring are full siblings or half siblings, and let $\alpha$ measure the deviation of genotype frequencies from Hardy-Weinberg proportions.

**Theorem (Wang, 2009).** The inbreeding effective size of the parental generation satisfies

$$
\frac{1}{N_e} = a(\alpha)\,Q_{FS} + b(\alpha)\,Q_{HS} + c(\alpha, N_m, N_f),
$$

with explicit coefficients $a$, $b$, $c$ for each mating system. Replacing $Q_{FS}$ and $Q_{HS}$ by the sibship frequencies reconstructed from multilocus genotypes of a single sample gives an estimator of $N_e$ whose bias is small when the sibship reconstruction is accurate.

## Depends on

- [Inbreeding, variance and eigenvalue effective population sizes](../../population-genetics/effective-population-size/effective-population-size-definitions.md)
- [Kinship coefficient by Malécot's recursion](../../quantitative-genetics/pedigree-kinship-and-inbreeding/kinship.md)

## Proof depends on

- [Effective population size and the variance in family size](../../population-genetics/effective-population-size/effective-size-and-variance-in-family-size.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Offspring cohort from a finite parental generation and pairwise sibship probabilities.
2. Relation between the rate of coancestry, the sibship probabilities and the inbreeding effective size.
3. Estimator of $N_e$ from reconstructed sibships and its properties.

## Sources

- [Wang, *A new method for estimating effective population sizes from a single sample of multilocus genotypes*, Molecular Ecology (2009)](https://doi.org/10.1111/j.1365-294X.2009.04175.x)
