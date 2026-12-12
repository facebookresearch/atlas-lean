# Elimination probability of the renewal model with gamma posterior

For an incidence curve
`I` and a day `s`, `z_s` is the probability that the count of every day `j > s` is `0`, under the
law of the curve in which the counts of the days `0, …, s` are those of `I` and, for every
`j ≥ s`, the count of day `j + 1` given those of the days `0, …, j` follows their one-step
posterior predictive `posteriorPredictive j`: the Ionescu–Tulcea trajectory law
`ProbabilityTheory.Kernel.traj` of these kernels started from the counts of `I` up to day `s`.
The counts of `I` after day `s` and the count of day `0` are not read.

## Sources

- Parag, Donnelly, Jha and Thompson (2020), Results, Eq. (5) (the probability that `I_{s+1} = I_{s+2} = ⋯ = 0` given `I_1, …, I_s`) and Eq. (7) (the one-step predictive factors, each conditioning on the observed curve followed by hypothesized zeros); the trajectory law is original to this formalization.
