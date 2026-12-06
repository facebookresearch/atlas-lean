# Transient weights of the immigration–death chain

For an immigration rate `κ`, a
per-capita death rate `γ`, an initial state `m₀` and a time `t`, put `q = e^{-γ t}` and
`ν = (κ / γ)(1 - q)`, with `κ / 0 = 0`. The weight of the state `n` is the convolution

`immigrationDeathLaw κ γ m₀ t n = ∑_{i + j = n} C(m₀, i) q^i (1 - q)^(m₀ - i) · e^{-ν} ν^j / j!`

of the binomial weights `StatMech.Percolation.binomialOffspringPMF m₀ q i`, with the exponent
`m₀ - i` truncated at `0`, and the Poisson weights with parameter `ν`, for all real `κ`, `γ` and
`t`.

## Sources

- not stated in the main text of P. E. Parham and E. Michael, *Modeling the effects of weather and climate change on malaria transmission*, Environ. Health Perspect. 118 (2010), 620–626, which refers to its Supplemental Material for its stochastic population model. Defining the weights for all real `κ`, `γ` and `t` is original to this formalization.
