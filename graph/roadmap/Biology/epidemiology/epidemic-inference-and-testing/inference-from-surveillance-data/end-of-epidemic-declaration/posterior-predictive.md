# One-step posterior predictive of the renewal model with gamma posterior

Given the counts
`x_0, …, x_j` of the days `0, …, j`, the law of the count of day `j + 1`: the Poisson law of mean
`Λ_{j+1} R` mixed over `R ∼ Gam(α_{τ(j)}, β_{τ(j)})` (shape and scale), where, for the curve that is
`x` up to day `j` and `0` after, `Λ_u` is the total infectiousness, `τ(j) = {j - k + 1, …, j}` is
the look-back window cut at day `1`, `α_{τ(j)} = a + ∑_{u ∈ τ(j)} x_u` and
`β_{τ(j)} = 1 / (c + ∑_{u ∈ τ(j)} Λ_u)`. The mixing law is Mathlib's `gammaMeasure` of shape
`α_{τ(j)}` and rate `1 / β_{τ(j)}`; a negative mean is read as `0`, and the count of day `0` is not
read.

## Sources

- Parag, Donnelly, Jha and Thompson (2020), Methods: the posterior predictive of the next count, the Poisson renewal model marginalised over the gamma posterior of Eq. (1); cutting the window at day `1` and reading a negative mean as `0` are original to this formalization.
