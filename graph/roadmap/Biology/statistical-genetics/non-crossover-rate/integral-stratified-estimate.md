# The stratified estimate is unbiased

For a probability law `μ` stratified into bins `S`
with shares `S.weight b`, a measurable event `E`, and positive counts `m b`, let `x` follow
`S.sampleLaw m`: `m b` independent draws from `μ` conditioned on bin `b`, independent across bins.
The stratified estimate from the numbers `n b` of draws of bin `b` in `E` has integral
`ncoRate μ E`:

`∫ stratifiedEstimate S.weight n m d(S.sampleLaw m) = ncoRate μ E`.

## Sources

- A. L. Williams, G. Genovese, T. Dyer et al., eLife 4 (2015) e04637 (Results, "Rate of NCO events and their location in the two sexes": the estimate weighted by the proportion of the autosomes in each recombination-rate bin); derived here from the unbiasedness of the stratified estimator (`Stratification.integral_estimator`) for the indicator of `E`.
