# Intergap Excess

Fraction of ungapped nucleotides over-represented relative to the fitted prediction.
Use `ℓmin = 20` for the human–mouse cutoff. The real-valued interpretation requires
summable length-weighted counts and positive `ungappedMass`, as in the wanted statement;
otherwise this is a totalized formula. The source treats this statistic as a rough
upper bound on the selected-site fraction, rather than identifying the two.
Selection can lengthen segments, and rate variation can produce mixtures of geometric
curves. Inferring positive fitted excess, or removing that excess by covariate
stratification, additionally requires specifying the fit and the covariate model.
