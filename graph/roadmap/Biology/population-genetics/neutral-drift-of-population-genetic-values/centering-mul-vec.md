# Centering subtracts the mean and drops the last entry

For $M = n + 1$ populations and
every vector $z \in \mathbb R^M$, entry `i` of `centering n *ᵥ z` is
$z_i - \frac1M \sum_j z_j$, for `i` among the first $M - 1$ populations.

## Sources

- J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation", *PLoS Genetics* 10 (2014), e1004412, the section "Fitting the Model and Standardizing the Estimated Genetic Values" and Equation (16).
