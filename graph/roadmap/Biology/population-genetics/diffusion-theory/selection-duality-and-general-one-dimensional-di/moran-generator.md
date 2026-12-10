# Moran Generator

The Moran generator applied to a function `f` of the configuration, at `x`, for population size
`N`, selection rate `s`, mutation rate `u` and mutation probabilities `ν`. For each ordered pair
`(i, j)` of individuals, `i = j` included, `j` takes the type of `i` at rate `r / N`, where `r` is
the individual rate of the type of `i` in the fecundity reading and of the type of `j` in the
viability reading; and each individual `i` takes type `a` at rate `u ν(a)`. Thus the value is
`∑ i, ∑ j, (r / N) (f (x[j ↦ x i]) - f x) + ∑ i, ∑ a, u ν(a) (f (x[i ↦ a]) - f x)`, where
`x[j ↦ b]` is `x` with the type of `j` set to `b`; a change that leaves `x` as it is contributes
zero.
