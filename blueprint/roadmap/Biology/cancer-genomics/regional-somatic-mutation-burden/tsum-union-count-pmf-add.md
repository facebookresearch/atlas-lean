# Upper-tail `p`-value over a union of regions

For finitely many regions with independent
rates, under `unionCountPMF`, with `μ r, σsq r > 0`, `C ≥ 0` and `p r ≥ 0` on `I r`, the
uncorrected `p`-value of an observed total count `m`, `P(N ≥ m) = ∑_{k ≥ 0} P(N = k + m)`, is
`1 - ∑_{k < m} ∑_{j} ∏_r NB_r(j r)`, one minus the masses below `m` of the convolution of the
regions' negative binomial laws (`unionCountPMF_eq_sum_prod_negBinomialPMF`).
