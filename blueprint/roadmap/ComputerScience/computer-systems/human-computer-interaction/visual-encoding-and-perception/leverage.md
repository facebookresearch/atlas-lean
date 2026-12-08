# Leverage

Diagonal leverage scores for a simple linear regression with an intercept:
`h i = 1/11 + (x i - x̄)²/S_xx`, where `x̄` is the population mean
(`Causality.popMean`) and `S_xx` is the unnormalized centered sum of squares.
For set IV, with ten points at `x = 8` and one at `x = 19` (mean `9`,
`S_xx = 110`), the ten points have leverage `1/10` and the high-leverage point
has leverage `1`.
