# The Hi-C count law under scaled distances

For all features `F` and coefficients `β`,
every `r > 0`, every configuration `x` with pairwise distinct bead positions and every
configuration `y` with `dist (y i) (y j) = r * dist (x i) (x j)` for all loci,
`contactCountLaw F (β.rescale r) y = contactCountLaw F β x`: the counts cannot distinguish `x`
from the configurations similar to it.

## Sources

- M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893, Methods, "The BACH algorithm", the Poisson model display, and Text S1, Section 1.4, "Normalization of the scale" (the scale parameter `β₀` is not identifiable with the structure under any similarity transformation).
