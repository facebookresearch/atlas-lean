# Closed-form estimates with given relative rates

For compatible data, let `θ̂` with
relative rates `r` maximize the log-likelihood over all parameters with rates `r`, and let the
synonymous sites carry positive weight, `E_s(r) = ∑_i r_i L (i, s) > 0`. Then

`t̂ = n_s / E_s(r)` and `ω̂_k = (n_k / E_k(r)) / (n_s / E_s(r))`

for every impact `k` with `E_k(r) = ∑_i r_i L (i, k) > 0`, where `n_k = ∑_i n (i, k)` is the
number of mutations of impact `k`: the synonymous mutations alone estimate the density, and each
ratio is the observed number of mutations of its impact over the number `t̂ E_k(r)` expected
under neutrality.

## Sources

- I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21 (PMC5720395), STAR Methods, "Modeling variable mutation rates across genes: dNdScv".
