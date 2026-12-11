# The composition ratio does not increase with the chemotherapeutic dose

The ratio
`R(u) = Params.ratio u` is antitone in `u` over all real `u`: if `u ≤ u'`, then `R(u') ≤ R(u)`.
At a positive steady state `(N₁, N₂, K)` for the doses `u` and any `v`, `R(u) = N₁ / N₂`
(`Params.field_eq_zero_iff`).
