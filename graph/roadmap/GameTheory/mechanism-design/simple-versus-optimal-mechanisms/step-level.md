# One agent, in level form

Let `S ≥ 0` and `r ≥ 0`, and put `S' = S + log (1 + r)`,
`P = levelPrice` and `Q̂ = levelQ`. Then
`r - log (1 + r) ≤ r / P(S') - (Q̂ S' - Q̂ S)`.

For `S > 0` and `r > 0` this is the first inequality of (11) in Lemma 3.6 of the source with
`p = P(S') < p′ = P(S)` and `p q = r` (then `V(p) - V(p′) = log (1 + r)`). For
`r = 0` both sides are `0`. For `S = 0` the previous price is the source's `p′ = ∞`, with
`Q(∞) = V(∞) = 0`: the bound is the limit form `step_top`, which the source uses only through the
convention `v̄₁ = ∞` in the proof of Lemma 3.7.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, Lemma 3.6 and the proof of Lemma 3.7.
