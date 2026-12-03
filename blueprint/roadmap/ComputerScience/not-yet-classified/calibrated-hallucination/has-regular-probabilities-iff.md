# Has Regular Probabilities iff

`HasRegularProbabilities` is equivalent to its divided form, for any weights
`w` and functions `D i`: for every sample `x` with `Z = ∑ i, w i * P_i(x) > 0`,
where `P_i(x) = trainProb (D i) x`, and all `y, y'` outside `observed f bot x`,
`(∑ i, w i * P_i(x) * p_i(y)) / Z = (∑ i, w i * P_i(x) * p_i(y')) / Z`, for
`p_i = pushforward f (D i)`. When `w` and every `D i` are probability vectors,
`Z` is the probability of drawing the sample `x` and each quotient is a
conditional expectation, so this is the conditional form of Definition 4,
`E[p(y) | x] = E[p(y') | x]`.
