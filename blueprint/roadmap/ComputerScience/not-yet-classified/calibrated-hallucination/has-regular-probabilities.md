# Has Regular Probabilities

Regular probabilities, cross-multiplied, defined for any weights `w` and
functions `D i`: for every sample `x : Fin n → X` with `0 < ∑ i, w i * P_i(x)`,
where `P_i(x) = trainProb (D i) x`, and all `y, y'` outside `observed f bot x`,
`∑ i, w i * P_i(x) * p_i(y) = ∑ i, w i * P_i(x) * p_i(y')` for
`p_i = pushforward f (D i)`. When `w` and every `D i` are probability vectors,
this is Definition 4 (see `hasRegularProbabilities_iff`).
