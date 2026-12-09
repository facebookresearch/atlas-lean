# Positive regression dependence from a monotone representation

Suppose that for every
`i ∈ H0` the whole p-value vector is `F (p i) W`, where `W` is a random element independent of `p i`
and `F` is jointly measurable and nondecreasing in its first argument. Then `p` is PRDS on `H0`:
given `p i = x`, the vector is `F x W` with `W` keeping its law, so
`P(P ∈ D | p i = x) = P(F x W ∈ D)`, nondecreasing in `x` for increasing `D`.

## Sources

- the PRDS definition of Benjamini & Yekutieli (2001); the criterion has no named source theorem and is proved directly from `isPRDSOn_iff_setLIntegral`.
