# Parental-age effects on de novo mutations of one type

**Parental-age effects on de novo mutations of one type** (Gao et al. 2023, Materials and
methods). The model's mean number of de novo mutations of the type that a child inherits from
its father is `paternalSlope * Gp + paternalIntercept` when the father's age at conception is
`Gp` (`paternalMean`), and from its mother `maternalSlope * Gm + maternalIntercept` when the
mother's age at conception is `Gm` (`maternalMean`); where such a mean is nonnegative, the count
is modelled as Poisson with that mean. The four parameters are arbitrary real numbers (in the
source, maximum-likelihood estimates from parent–offspring trios); an intercept extrapolates a
mean to age zero, and an intercept or a mean may be negative.
