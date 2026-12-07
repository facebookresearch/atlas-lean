# Count Law

Marginal count measure: draw the gamma effect `W` fitted to mean `exp(s/2)` and variance
`exp(s) (exp(s) − 1)`, then draw `Y` from the negative binomial kernel with size `φ` and
mean `max(c W, 0)`. For `s > 0`, `c ≥ 0` and `φ > 0`, `m = E[Y] = c exp(s/2)` and
`Var(Y) = m + m² (exp(s) − 1) + m² exp(s) / φ`. Size zero gives zero counts, not this formula.
