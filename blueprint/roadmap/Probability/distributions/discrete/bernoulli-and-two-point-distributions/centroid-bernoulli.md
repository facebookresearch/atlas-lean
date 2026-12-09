# Centroid–dispersion multivariate Bernoulli law

For a centroid `μ : ι → Bool` and
dispersions `ε : ι → [0, 1]` over a finite index set `ι`, this is the product measure on
`ι → Bool` of the Bernoulli laws `Ber(!μ j, μ j, ε j)`, `j : ι`, where `Ber(x, y, p)` gives mass
`p` to `x` and mass `1 - p` to `y`:
`Measure.pi fun j => bernoulliMeasure (!μ j) (μ j) (ε j)`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (`ε_kj` is the dispersion around the centroid `μ_kj`).
