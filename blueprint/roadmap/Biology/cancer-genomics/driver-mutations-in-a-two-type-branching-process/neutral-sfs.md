# Neutral spectrum of a deterministic population

For a population size `N`, a mutation
rate `ν`, a time `t` and a frequency `f`,
`neutralSFS ν N t f = ν ∫_{s ≤ t, f N(s) ≤ 1} N(s) ds`: mutations arise at rate `ν N(s)` up to
time `t`, and one arising at time `s` is given frequency `1 / N(s)`. The integral is Bochner's
(`0` when the integrand is not integrable on that set).

## Sources

- H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Methods (Simple derivations of the `1/f` spectrum, proof of Theorem 2).
