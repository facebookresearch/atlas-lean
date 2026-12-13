# Proportion of infected individuals responsible for 80% of transmission

For a
negative-binomial offspring law with mean `R` and dispersion `k`, with `q = k / (k + R)` and
`NB(x; k, q) = nbPmf R k x`, `p₈₀` is given by `1 - p₈₀ = ∫₀^X NB(⌊x⌋; k, q) dx`, where `X` is the
infimum of the solutions `X > 1` of `1 - 0.8 = (1 / R) ∫₀^X ⌊x⌋ NB(⌊x⌋; k, q) dx`, read as `0` when
there is none. Meaningful for `R > 0` and `k > 0`, where this is the proportion of Endo et al.; at
`R = 0` the factor `1 / R` is read as `0`.

The source's version: Endo et al. define `p₈₀` by the same formula, with `X` satisfying the same
equation.

## Sources

- A. Endo, Centre for the Mathematical Modelling of Infectious Diseases COVID-19 Working Group, S. Abbott, A. J. Kucharski and S. Funk, "Estimating the overdispersion in COVID-19 transmission using outbreak sizes outside China", Wellcome Open Research 5 (2020) 67, version 3 (the version read), Methods, "Proportion responsible for 80% of secondary transmissions".
