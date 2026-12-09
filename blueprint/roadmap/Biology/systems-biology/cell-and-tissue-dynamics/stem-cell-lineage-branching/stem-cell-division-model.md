# Stem cell division model

Clayton–Klein–Simons stem-cell division model. Each cell has an exponential rate-`λ`
lifetime independent of its outcome and all other cells: two stem daughters with probability
`rPlus`, one stem and one committed daughter with probability `1-rPlus-rMinus`, or two
committed daughters with probability `rMinus`. The generation construction gives the stem
count, including asymmetric divisions that leave its value unchanged.

For any finite initial count `N₀`, this is a time-homogeneous Markov birth–death process:
its transition probabilities are the convolutions of Kendall's law, its generator has birth
rate `rPlus*λ*n` and death rate `rMinus*λ*n`, and zero is absorbing. Its integrable count has
mean `N₀*exp((rPlus-rMinus)*λ*t)`. Homeostatic criticality is the positive balance
`rPlus=rMinus=r>0`, under which this mean stays `N₀`. The product law for each clock/outcome
pair and independence across vertices encode the independent cell dynamics. Supplied cell
variables are measurable on the probability space, so their counts generate a sub-sigma-algebra.

## Sources

- E. Clayton et al., "A single type of progenitor cell maintains normal epidermis", Nature 446 (2007), 185–189, Supplementary Information, https://doi.org/10.1038/nature05574; A. M. Klein and B. D. Simons, "Universal patterns of stem cell fate in cycling adult tissues", Development 138(15) (2011), 3103–3111, Box 1, https://doi.org/10.1242/dev.060103.
