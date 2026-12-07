# Reads Likelihood eq prod

The single-sample likelihood at `a` is the product of `pairLikelihood run r a` over all
entries `r` of the read list, with multiplicity. For the empty list the product is one.

## Sources

- Product form of the model of Shukla et al. (2015), Online Methods, “Allele inference”, <https://doi.org/10.1038/nbt.3344>.
