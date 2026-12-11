# Component Law

Conditional law of the three component arrays given genotypes `s`, covariates `f`, the prior
blocks and the loadings: all entries independent; entry `(g, j)` of component `i` is Gaussian (via
`precisionNormal`) with mean `predictor G J N C K s f r l i (g, j)` and precision the noise
precision of gene `g`, the same for the three components.
