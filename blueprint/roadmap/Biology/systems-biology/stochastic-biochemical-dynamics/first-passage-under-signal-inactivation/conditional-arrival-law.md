# Exponentially tilted conditional arrival law

The measure `firstPassageLaw f`
tilted by `Real.exp (-rate * t)` and normalized by its integral against that measure:
its density relative to `firstPassageLaw f` is
`ENNReal.ofReal (Real.exp (-rate * t) / arrivalProbability f rate)`.
