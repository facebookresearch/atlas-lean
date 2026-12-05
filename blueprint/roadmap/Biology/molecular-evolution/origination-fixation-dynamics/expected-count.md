# Expected count of a mutation type per generation

The model's mean number of de novo
mutations of the type in a child whose father is `Gp` and whose mother is `Gm` years old at
conception, the sum of the paternal and maternal means:
`expectedCount e Gp Gm = paternalMean e Gp + maternalMean e Gm = (βp * Gp + αp) + (βm * Gm + αm)`.
Where both means are nonnegative, it is the expected value `E[Xp + Xm]` of the child's count of
the type, for paternal and maternal counts `Xp` and `Xm` that are Poisson with these means
(`generationTime_of_mutationTypeRatios`); otherwise it is only the sum of the two linear
formulas.
