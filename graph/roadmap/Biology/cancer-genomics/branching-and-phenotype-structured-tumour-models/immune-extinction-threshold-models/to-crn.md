# Limit-system solutions solve the reaction-network mean-field equation

If `x` is a
solution of the immunotherapy limit system (`IsSolution`), then `x` solves the mean-field
equation `x' = ∑_r β_r(x) (prod r - src r)` of `StochasticCRNLLN` for the reaction network
`network` and the rate functions `rate`.

## Sources

- Baar et al. (2016), Section 2.3, Proposition 1 and the generator (2.3) (numbering of the preprint arXiv:1505.00452v3).
