# The pooled estimate under draws within bins

For a probability law `μ` stratified into
bins `S`, a measurable event `E` and counts `m b`, let the draws follow `S.sampleLaw m`, and let `n`
be the number of draws in `E`. The naive estimate from all draws, `n / ∑_b m b`, has integral

`∫ naiveEstimate n (∑_b m b) d(S.sampleLaw m) = ∑_b (m b / ∑_b' m b') (μ[|S.cell b]).real E`.

For a positive total number of draws, the weights are the fractions of all draws contributed by
the respective bins. If all counts are zero, the pooled estimate and every weight are zero by the
real-division convention.

## Sources

- A. L. Williams, G. Genovese, T. Dyer et al., eLife 4 (2015) e04637 (Results, "Rate of NCO events and their location in the two sexes": the array data are enriched for regions of high recombination, which the weighting by the proportion of the autosomes accounts for); derived here: each draw of bin `b` lies in `E` with probability `μ(E | bin b)`.
