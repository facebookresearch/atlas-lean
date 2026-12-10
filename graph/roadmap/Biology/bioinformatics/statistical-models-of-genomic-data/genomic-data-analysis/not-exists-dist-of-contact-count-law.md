# The Hi-C counts do not determine the absolute scale

For `n ≥ 2` loci, all features `F`
and every coefficient vector `β`, there is no map `D` from laws on `LocusPair n → ℕ` to distance
matrices with `D (contactCountLaw F (β.rescale c) x) i j = dist (x i) (x j)` for every `c > 0`,
every configuration `x` with pairwise distinct bead positions and all loci `i`, `j`: even with
`β₁`, `βenz`, `βgcc` and `βmap` known, the counts cannot tell the intercept from the scale.

## Sources

- M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893, Text S1, Section 1.4, "Normalization of the scale", and Figure S2C–D (the scale is adjusted against FISH distances).
