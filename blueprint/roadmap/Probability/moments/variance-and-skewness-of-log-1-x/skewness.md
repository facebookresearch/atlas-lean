# Skewness

The skewness of a real random variable `X` under `μ`: its third central moment
`centralMoment X 3 μ = E (X - E X)³` divided by the cube `√(Var X)³` of its standard deviation.
It is `0` when the variance is `0`, as Mathlib's variance is for an almost everywhere strongly
measurable `X` outside `L²` under a finite measure.
