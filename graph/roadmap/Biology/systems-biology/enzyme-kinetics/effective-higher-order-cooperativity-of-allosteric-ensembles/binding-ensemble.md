# Binding Ensemble

A molecule with `n` sites and `N` conformations in equilibrium. `prob` is the strictly
positive probability distribution conditional on no site being occupied. `K c i S h` is the
positive association constant in conformation `c` at a free site `i` with occupied set `S`;
`h` witnesses that `i` is free. `μ c S` is the product of the constants along any path adding
the sites of `S`, with initial weight one. Association constants are numerical values in a
common inverse concentration unit; the weight of `S` uses its `S.card`-th power. The distribution
excludes `N = 0`; for `n = 0` only the empty pattern occurs.

## Sources

- [J. W. Biddle, R. Martinez-Corral, F. Wong and J. Gunawardena, *Allosteric conformational ensembles have unlimited capacity for integrating information*, eLife 10 (2021), e65498 (Results, HOC definition and Eq. 18) (not read; unverified)](<https://doi.org/10.7554/eLife.65498>).
