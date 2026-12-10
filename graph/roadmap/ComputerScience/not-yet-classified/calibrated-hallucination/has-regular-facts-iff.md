# Has Regular Facts iff

`HasRegularFacts` is equivalent to its divided form, for any weights `w` and
functions `D i`: for every sample `x` with `Z = ∑ i, w i * P_i(x) > 0`, where
`P_i(x) = trainProb (D i) x`, and all `y, y'` outside `observed f bot x`,
`(∑_{i : y ∈ F_i} w i * P_i(x)) / Z = (∑_{i : y' ∈ F_i} w i * P_i(x)) / Z`, for
`F_i = facts f bot (D i)`. When `w` and every `D i` are probability vectors,
`Z` is the probability of drawing the sample `x` and each quotient is a
conditional probability, so this is the conditional form of Definition 3,
`Pr[y ∈ F | x] = Pr[y' ∈ F | x]`.
