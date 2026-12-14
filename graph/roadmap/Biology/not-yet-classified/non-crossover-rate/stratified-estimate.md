# Stratified estimate

For a finite type `J`, `w : J → ℝ` and `n m : J → ℕ`,
`stratifiedEstimate w n m = ∑_b w b * (n b / m b)` in `ℝ`, a term with `m b = 0` being `0`.

## Sources

- introduced here, for the stratified estimate of the non-crossover rate of A. L. Williams, G. Genovese, T. Dyer et al., *Non-crossover gene conversions show strong GC bias and unexpected clustering in humans*, eLife 4 (2015) e04637 (Results, "Rate of NCO events and their location in the two sexes"), which is stated there for six recombination-rate bins of the HapMap2 map, as the sum of the rates `n_b / m_b` of the bins, each weighted by the proportion `w_b` of the autosomes in the bin.
