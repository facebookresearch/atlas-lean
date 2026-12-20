# Mechanism revenue is at most `ρ M`, with integrable report slices

Assume the hypotheses of
`integral_sum_payment_le_alaeiRho_mul_law`: independent regular laws `ν i` on `[0, ∞)`; `M` bounding
the expected receipt at every price `r > 0`; nonnegative allocations, measurable and ex post
feasible (so at most `1`); jointly integrable payments; interim incentive compatibility at every
nonnegative true type against every nonnegative report; and a nonnegative truthful interim utility
at type `0`. Assume moreover that every report slice `t ↦ x (update t i s) i` with `s ≥ 0` is
integrable (`HasIntegrableReportSlices`). Then `∫ ∑ i, x t i d(∏ ν) ≤ alaeiRho * M`, with
`alaeiRho = 1 + V(Q⁻¹(1))`, where `Q⁻¹(1) = alaeiThreshold` is the unique `p > 1` with
`alaeiQ p = 1`.

The proof does not use the slice hypothesis. Its role is interpretive: with it, `interimPayment` is
the ordinary expected payment at every nonnegative report, so the incentive and participation
hypotheses compare actual expected payments.

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, §2 (p. 4) and Theorem 1.1 (p. 2, upper bound).
