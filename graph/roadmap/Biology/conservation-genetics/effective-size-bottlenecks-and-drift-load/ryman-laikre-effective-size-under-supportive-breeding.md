# Ryman and Laikre's effective size of a population under supportive breeding

When a fraction $x$ of breeders comes from a captive broodstock of effective size $N_c$, the combined effective size satisfies $1/N_e = x^2/N_c + (1-x)^2/N_w$ and can fall below that of the wild population.

Consider a population in which, each generation, a fraction $x \in [0,1]$ of the reproducing individuals are offspring of a captive broodstock of effective size $N_c \gt 0$ and the remaining fraction $1-x$ are offspring of wild parents with effective size $N_w \gt 0$, with captive and wild parents drawn from the same population, and with the drift contributed by the captive and wild components independent given the parental allele frequencies, so that their allele-frequency changes are uncorrelated.

**Theorem (Ryman and Laikre, 1991).** The variance effective size of the combined population satisfies

$$
\frac{1}{N_e} = \frac{x^2}{N_c} + \frac{(1-x)^2}{N_w}.
$$

Hence, for $0 \lt x \le 1$, supportive breeding gives $N_e \gt N_w$ if and only if $x \lt 2N_c/(N_c + N_w)$, and $N_e \lt N_w$ whenever $x \gt 2N_c/(N_c + N_w)$, so intensive supplementation from a small broodstock reduces the total effective size.

## Depends on

- [Inbreeding, variance and eigenvalue effective population sizes](../../population-genetics/effective-population-size/effective-population-size-definitions.md)
- [Effective population size and the variance in family size](../../population-genetics/effective-population-size/effective-size-and-variance-in-family-size.md)

## Proof depends on

- [Total variance splits into true-score and error variance](../../../Probability/statistical-estimation/item-response-models/reliability-and-generalizability/variance-eq-variance-cond-exp-add-varian.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-component reproduction with captive and wild parents contributing fractions $x$ and $1-x$.
2. Variance of allele-frequency change from the two independent sampling components and the formula for $1/N_e$.
3. Comparison with $N_w$ and the condition on $x$ for a reduction in effective size.

## Sources

- [Ryman and Laikre, *Effects of Supportive Breeding on the Genetically Effective Population Size*, Conservation Biology (1991)](https://doi.org/10.1111/j.1523-1739.1991.tb00144.x)
