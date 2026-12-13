# Sampling individuals from a population at one time

`X` is the vector of type
frequencies of the population, with law `μ`, and `ξ j` is the type of the `j`-th sampled
individual: given `X`, the `ξ j` are independent with `P(ξ j = i | X) = Xᵢ`. In terms of the
joint law: for every `n`, every assignment `t` of types and every measurable `B`,
`P(X ∈ B, ξ j = t j for all j < n) = ∫_B ∏_{j<n} x_{t j} μ(dx)`.
