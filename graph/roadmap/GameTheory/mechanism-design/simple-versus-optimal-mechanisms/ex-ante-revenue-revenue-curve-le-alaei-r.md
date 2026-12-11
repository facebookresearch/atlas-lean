# The ex ante revenue is at most `ρ M`

Let finitely many bidders have independent values with
probability laws `ν i` on `[0, ∞)`, each regular (`IsRegular`, raw curve concave on `(0, 1]`), and
let the real `M` bound the expected receipt `∫ anonymousReceipt p d(∏ ν)` at every price `p > 0`.
Then `exAnteRevenue (fun i => revenueCurve (ν i)) ≤ alaeiRho * M`, with `alaeiRho = 1 + V(Q⁻¹(1))`,
where `Q⁻¹(1) = alaeiThreshold` is the unique `p > 1` with `alaeiQ p = 1`. Here `exAnteRevenue` is
the real supremum of `∑ i, revenueCurve (ν i) (q i)` over ex ante feasible `q` for these fixed
curves; no maximizing `q` is asserted.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, Theorem 1.1 (p. 2, upper bound) with Lemma 3.1 (p. 6); the source writes the ex ante relaxation (3) and the optimal pricing revenue (2) (p. 4) as maxima, and compares with (2) rather than with a bound `M`.
