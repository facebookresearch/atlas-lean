# Has Regular Facts

Regular facts, cross-multiplied, defined for any weights `w` and functions
`D i`: for every sample `x : Fin n → X` with `0 < ∑ i, w i * P_i(x)`, where
`P_i(x) = trainProb (D i) x`, and all `y, y'` outside `observed f bot x`,
`∑_{i : y ∈ F_i} w i * P_i(x) = ∑_{i : y' ∈ F_i} w i * P_i(x)` for
`F_i = facts f bot (D i)`. When `w` and every `D i` are probability vectors,
this is Definition 3 (see `hasRegularFacts_iff`).
