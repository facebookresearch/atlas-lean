# The naive estimate is unbiased

For a probability law `μ`, a measurable event `E` and
`m > 0` independent draws `x` from `μ`, the naive estimate from the number of draws in `E` has
integral `ncoRate μ E`:

`∫ naiveEstimate #{i | x i ∈ E} m d(μ^m)(x) = ncoRate μ E`.

## Sources

- A. L. Williams, G. Genovese, T. Dyer et al., eLife 4 (2015) e04637 (Results, "Rate of NCO events and their location in the two sexes"), which uses the observed fraction of converted sites among the informative sites as an estimate of the rate, assuming the informative sites unbiased with respect to recombination rate; derived here: the equality in expectation under independent draws, by the sample-mean identity applied to the indicator of $E$.
