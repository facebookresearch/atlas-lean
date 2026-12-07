# Within-sibship decomposition and direct genetic effects

Within-sibship centering, fixed-effects least-squares identification, and the direct-effect
interpretation of within-sibship regression. Each family contains at least two full siblings,
with allele counts in `Fin 3`. Coefficients minimize squared error; they are not defined by
the asserted ratio. Divided coefficient formulas require nonzero within-family variation.

Mendelian segregation is expressed by the joint conditional Bernoulli law of the paternal and
maternal transmitted alleles of all siblings, given their shared parental genotypes. Its
product form records conditional independence of transmissions. Conditional-expectation
identities hold almost everywhere on an arbitrary probability space. Orthogonality to an
arbitrary family-level variable is stated for the pooled sibling score. Individual
orthogonality to a family confounder is additionally stated when transmission success
probabilities remain Mendelian conditional on pre-segregation family information containing
the parental genotypes. Each deviation is uncorrelated with every parental-genotype function.

The causal refinement uses an additive potential-phenotype model: changing an individual's
allele count while fixing the other inputs has direct effect `βD` per allele. Finite second
moments and explicit orthogonality of the adjustment covariates and residual error to the
pooled within-sibship score are required for the population regression interpretation.
These regression exogeneity conditions are separate from parental conditional centering.
The same covariates (age, sex, and principal components) occur in both regression designs.
Population-stratification, assortative-mating, and parental indirect contributions are shared
by siblings and disappear from the within coefficient. A sibling-specific indirect
contribution remains explicitly; if it is `θ` times the sum of the other siblings' allele
counts, the coefficient is `βD - θ`. This is an instance of the general sibling contribution.

## Sources

- L. J. Howe, M. G. Nivard, T. T. Morris, et al., "Within-sibship genome-wide association analyses decrease bias in estimates of direct genetic effects", Nature Genetics (2022), https://doi.org/10.1038/s41588-022-01062-7.
