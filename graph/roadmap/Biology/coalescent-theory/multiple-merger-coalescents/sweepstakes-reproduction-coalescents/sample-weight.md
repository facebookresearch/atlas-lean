# One generation given the potential offspring

The probability that the parent map is
`f` given the potential offspring numbers `x`, with `S = ∑ i, x i`. If `S ≥ N`, the children are
`N` potential offspring sampled uniformly without replacement and listed in uniformly random
order, and the probability is `∏_i (x_i)_{ν_i} / (S)_N`, where `ν_i = #{c | f c = i}` is the
number of children of `i` (`CanningsModel.offspring f i`) and `(x)_k` is the falling factorial
(`Nat.descFactorial`): the `(S)_N` ordered samples are equally likely, and `∏_i (x_i)_{ν_i}` of
them give the parent map `f`. If `S < N`, the population is unchanged, each individual being its
own parent; with the children in uniformly random order, the parent map is then a uniformly
random bijection, of probability `1 / N!` each (an injective map `Fin N → Fin N` is a
bijection). The weights sum to `1` (`sum_sampleWeight`).
