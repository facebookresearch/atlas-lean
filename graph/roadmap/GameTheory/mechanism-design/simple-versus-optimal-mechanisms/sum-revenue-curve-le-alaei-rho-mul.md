# `∑ R_i (q_i) ≤ ρ M` at a feasible point

Let finitely many bidders have independent values
with probability laws `ν i` on `[0, ∞)`, each regular (`IsRegular`, raw curve concave on `(0, 1]`),
and let the real `M` bound the expected receipt `∫ anonymousReceipt p d(∏ ν)` at every price `p >
0`. Then for every ex ante feasible `q` (`q i ≥ 0`, `∑ i, q i ≤ 1`), `∑ i, revenueCurve (ν i) (q i)
≤ alaeiRho * M`, with `alaeiRho = 1 + V(Q⁻¹(1))`, where `Q⁻¹(1) = alaeiThreshold` is the unique `p >
1` with `alaeiQ p = 1`. Only this upper bound is proved; the source's Theorem 1.1 also states that
`alaeiRho` cannot be lowered.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, Theorem 1.1 (p. 2, upper bound) with Lemma 3.1 (p. 6), there with the optimal anonymous pricing revenue (2) in place of `M`.
