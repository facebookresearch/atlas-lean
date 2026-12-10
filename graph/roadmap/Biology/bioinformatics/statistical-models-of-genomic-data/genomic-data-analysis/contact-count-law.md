# Poisson beads-on-a-string model of Hi-C contact counts

For features `F`, coefficients
`β` and a configuration `x`, the joint law on `LocusPair n → ℕ` of the off-diagonal counts:
the product measure `Measure.pi` over the pairs `i < j` of the Poisson laws
`poissonMeasure (θ i j)` with rates `θ i j = contactRate F β x i j` (positive, passed to
`poissonMeasure` through `Real.toNNReal`).

## Sources

- M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893, Methods, "The BACH algorithm", the Poisson model display and the joint likelihood display.
