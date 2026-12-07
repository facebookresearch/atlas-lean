# Maternal mean of a mutation type

The model's mean number of de novo mutations of the
type that a child inherits from a mother of age `Gm` at conception,
`maternalMean e Gm = e.maternalSlope * Gm + e.maternalIntercept`, that is `βm * Gm + αm`. The
parameters are arbitrary real numbers, so it may be negative; where it is nonnegative, it is the
expected value of a maternal count that is Poisson with this mean
(`generationTime_of_mutationTypeRatios`).
