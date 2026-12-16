# Expected Counts

The expected counts `e_{ij} = (∑_{j'} x_{ij'}) / (∑_{i'} ∑_{j'} x_{i'j'}) · ∑_{i'} x_{i'j}`,
the peak's share of all fragments times the sample's total fragments in peaks. Meaningful for
nonnegative counts with a positive total (required by `gchromVAR` as `hX` and `htotal`); a
zero total gives `0` by Lean's convention `x / 0 = 0`.
