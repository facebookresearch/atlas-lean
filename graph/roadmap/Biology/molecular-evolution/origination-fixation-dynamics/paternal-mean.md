# Paternal mean of a mutation type

The model's mean number of de novo mutations of the
type that a child inherits from a father of age `Gp` at conception,
`paternalMean e Gp = e.paternalSlope * Gp + e.paternalIntercept`, that is `βp * Gp + αp`. The
parameters are arbitrary real numbers, so it may be negative; where it is nonnegative, it is the
expected value of a paternal count that is Poisson with this mean
(`generationTime_of_mutationTypeRatios`).
